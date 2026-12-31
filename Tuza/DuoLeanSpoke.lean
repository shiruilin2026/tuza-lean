import Tuza.DuoLeanChance

/-! # Conditional tickets for isolated or shared spokes at two short demands -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


open Credits (bit halfPow)
open Tuza.Requests (act)
open scoped Classical
namespace ShortDuo
variable (A : C.ShortDuo S e f g r s)
include h A

theorem lean_users (B : C.NamedSpoke f p s) :
    ∀ T ∈ C.exteriorBases f, C.ConditionalUser S T f p := by
  intro T ht
  obtain ⟨ht,k,hk,hout⟩ := mem_exteriorBases.mp ht
  obtain ⟨ht,b,d,t,H,_,rfl⟩ := C.mem_baseTriangles.mp ht
  have hn := mem_union_left (supplement G F) (IsFeasible.single_sub A.single A.right)
  have hn' := mem_union_left (supplement G F) (in_old_support (core_subset _ H.base_core))
  rw [mem_insert,mem_insert,mem_singleton] at hk
  obtain rfl := (hk.resolve_left (ne_of_mem_of_not_mem hn hout).symm).resolve_left
    (ne_of_mem_of_not_mem hn' hout).symm
  exact A.conditional_right h B ⟨hout,b,d,k,H,.inl ⟨hout,rfl⟩,.inl hout,ht⟩ ht

theorem lean_rebate (hf : (C.exteriorBases f).card = 1) (he : (C.exteriorBases e).card = 1)
    (H : C.BasicSpoke f T) (B : C.NamedSpoke f p s) :
    ∃ Z : (V → Bool) → Edges V, (∀ c, C.outerCovered e c (Z c) ∧
      (act f p c → C.outerCovered f c (Z c))) ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 171/4 := by
  obtain ⟨a,J⟩ := sole_exterior A.single A.left he
  obtain rfl := A.spoke_red h H J.2
  have hs := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  obtain ⟨x,u,v,rfl,rfl,rfl,rfl⟩ := named_contact hs (A.different_face h)
  rw [tri_rotate,eq_swap (a := x) (b := u),eq_swap (a := x) (b := v)] at A
  rw [eq_swap (a := x) (b := u)] at he J ⊢
  rw [eq_swap (a := x) (b := v)] at hf B ⊢
  exact A.lean_discount h J B.primary he hf

end ShortDuo

namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)
  (M : Contract C)
include h

theorem lean_spoke_shared (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1)
    (H : C.HasBasicSpoke f) (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P D L M i (367/4) := by
  obtain ⟨T,H⟩ := H
  obtain ⟨p,B,_⟩ := named_old A.single A.right H A.second
  obtain ⟨R,hr,hfee,hd⟩ := conditional_site h.feasible A.single (A.lean_users h B)
  obtain ⟨Z,hZ,hp⟩ := A.lean_rebate h hf he H B
  refine X.contract_net K P D L M (X.contract_home K P D L M rfl R hr Z
    (A.empty_tail h K hg).home_at (X.empty_bill K P D L i)
    (fun w t b c T h => (hm w t b c T h).elim) ?_ ?_)
  · intro σ c T d k I _ hu ha
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact False.elim (outer_paid h K I (hZ c).1 hu ha)
    · have hn : ¬act d p c := fun hh => outer_paid h K I ((hZ c).2 hh) hu ha
      rcases A.swap.duo_old h.feasible I hu B.primary with rfl|hh
      · exact False.elim (hn (BlockKit.unpaid_act hu I.2.2.2.1 B.primary.trial.blue))
      exact .inl (hd K σ c T hh hu hn)
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  rw [hfee,hf]
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  push_cast at hp' ⊢
  linarith only [hp']

theorem lean_spoke_alone (A : C.ShortDuo (X.entry i) e f g r s) (hg : C.fullTriangles g = ∅)
    (he : (C.exteriorBases e).card = 0) (hf : (C.exteriorBases f).card ≤ 2)
    (H : C.HasBasicSpoke f) (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P D L M i 90 := by
  obtain ⟨T,H⟩ := H
  obtain ⟨p,B,_⟩ := named_old A.single A.right H A.second
  obtain ⟨q,Q⟩ := A.first.basic.primary
  obtain ⟨R,hr,hfee,hd⟩ := conditional_site h.feasible A.single (A.lean_users h B)
  let Z : (V → Bool) → Edges V := fun c => if act f p c then {f} else ∅
  have hz : 72 * (𝔼 c, ((Z c).card : ℚ)) = 18 := by
    have hh (c) : ((Z c).card : ℚ) = bit (act f p c) := by
      by_cases hx : act f p c <;> simp [Z,hx]
    simp_rw [hh]
    change 72 * mass (act f p) = _
    rw [Tuza.Requests.activation B.triangle]; norm_num
  refine X.contract_net K P D L M (X.contract_home K P D L M rfl R hr Z
    (A.empty_tail h K hg).home_at (X.duo_any_full h K P D L Q.basic A.left)
    (fun w t b c T h => (hm w t b c T h).elim) ?_ ?_)
  · intro σ c T d k I _ hu ha
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rcases A.duo_old h.feasible I hu Q with rfl|hh
      · exact .inr (.inl ⟨rfl,rfl⟩)
      exact False.elim (notMem_empty _ (card_eq_zero.mp he ▸ hh))
    · have hn : ¬act d p c := fun hx => disjoint_left.mp ha I.demand_mem (by simp [Z,hx])
      rcases A.swap.duo_old h.feasible I hu B.primary with rfl|hh
      · exact False.elim (hn (BlockKit.unpaid_act hu I.2.2.2.1 B.primary.trial.blue))
      exact .inl (hd K σ c T hh hu hn)
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  rw [hfee,hz]
  have hp : ((C.exteriorBases f).card : ℝ) ≤ 2 := by exact_mod_cast hf
  push_cast
  linarith only [hp]

end RegularIndex
end
end Tuza.ColorPlan
