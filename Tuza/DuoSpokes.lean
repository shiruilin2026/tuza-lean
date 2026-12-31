import Tuza.DuoConditional

/-! # The two spoke cases when the third list is empty (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}


theorem ExteriorOption.hit_act (H : C.ExteriorOption e r)
    (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (ht : {e,m,r} ∈ triangles G) (hn : ¬K.secured true σ c {e,m,r}) :
    act e m c := by
  obtain ⟨a,d,hc,hu⟩ := H.triangle
  obtain rfl := partner_of_same_red hu ht
  exact BlockKit.unpaid_act hn (C.single_edge_blue hf hs he) (hc.blue hf)

omit [DecidableEq V] [Fintype V] in
theorem duo_hits (H : Tuza.Requests.Hits R T) : ¬Disjoint T R :=
  fun h => let ⟨_,hr,ht⟩ := H; disjoint_left.mp h ht hr

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s) (K : C.BlockKit)
include D h

theorem two_probes (hg : C.fullTriangles g = ∅) (A : C.SpokeSide S e f)
    (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 1) :
    K.DuoOutcome S := by
  obtain ⟨A,T,B⟩ := A
  obtain ⟨a,H⟩ := sole_exterior D.single D.left he
  obtain ⟨b,J⟩ := sole_exterior D.single D.right hf
  obtain ⟨rfl,_,_,l,m,p,rfl,hb,ht,hu,_,hh,hz⟩ := D.shared_spoke h B H J
  have P : C.NamedSpoke f l a := ⟨⟨_,D.single,D.right⟩,hb,D.second.basic.1,(B.basic |> C.mem_basicTriangles.mp).1⟩
  refine D.conditional_pay (U := {{e,m,a},{f,p,b}}) h K hg A P (shortSpoke f l e m p a)
    ((shortSpoke_local _ _ _ _ _ _).mono (by decide))
    (fun c ha => duo_hits ((hh c ha).1 ha)) ?_ ?_ ?_ ?_
  · intro W hW
    rcases mem_union.mp hW with hW|hW
    · rw [sole_option he H ht hW]; simp
    rw [sole_option hf J hu hW]; simp
  · intro W hW
    rw [mem_insert,mem_singleton] at hW
    rcases hW with rfl|rfl
    · exact D.conditional_left h A P H ht
    exact D.conditional_right h P J hu
  · intro σ c W k z _ hW hn ha
    rw [mem_insert,mem_singleton] at hW
    rcases hW with rfl|rfl
    · exact duo_hits ((hh c ha).2.1 (H.hit_act h.feasible D.single D.left ht hn))
    exact duo_hits ((hh c ha).2.2 (J.hit_act h.feasible D.single D.right hu hn))
  have hcard : (({{e,m,a},{f,p,b}} : Finset (Edges V)).card : ℚ) ≤ 2 := by
    exact_mod_cast (card_le_two : ({{e,m,a},{f,p,b}} : Finset (Edges V)).card ≤ 2)
  linarith only [hz,hcard]

open Credits (bit) in
theorem single_probe (hg : C.fullTriangles g = ∅) (A : C.SpokeSide S e f)
    (he : (C.exteriorBases e).card = 1) (hf : (C.exteriorBases f).card = 0) :
    K.DuoOutcome S := by
  classical
  obtain ⟨A,T,B⟩ := A
  obtain ⟨a,H⟩ := sole_exterior D.single D.left he
  obtain rfl := D.spoke_red h B H.2
  obtain ⟨l,P,rfl⟩ := named_old D.single D.right B D.second
  obtain ⟨m,d,hc,ht⟩ := H.triangle
  obtain ⟨p,Q⟩ := D.first.basic.primary
  have hU : ∀ W ∈ ({{e,m,a}} : Finset (Edges V)), C.ConditionalUser S W f l := by
    intro W hW
    obtain rfl := mem_singleton.mp hW
    exact D.conditional_left h A P H ht
  obtain ⟨R,hr,hq,hd⟩ := conditional_site h.feasible D.single hU
  let Z (c : V → Bool) := (if act e p c then ({r} : Edges V) else ∅) ∪
    (if act f l c then {a} else ∅)
  refine .stop (BlockKit.DuoPlan.make (D.empty_tail h K hg).home_at R hr Z ?_ ?_ ?_)
  · exact ((act_local e p).by_two (act_local f l) Z
      (fun _ _ h g => by simp [Z,h,g])).mono (by decide)
  · intro σ c W k t I _ hn hdis
    rcases D.basic_heads h K Q.triangle P.triangle I hn with ⟨hm,ha⟩|⟨hm,ha⟩|ha
    · exact False.elim (disjoint_left.mp hdis hm (by simp [Z,ha]))
    · exact False.elim (disjoint_left.mp hdis hm (by simp [Z,ha]))
    have ho := I.option ha
    have hk := I.2.2.1
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · obtain rfl := sole_option he H ht ho
      exact .inl (hd K σ c _ (mem_singleton_self _) hn (fun hA =>
        disjoint_left.mp hdis (by simp : a ∈ _) (by simp [Z,hA])))
    · exact False.elim (notMem_empty _ (card_eq_zero.mp hf ▸ ho))
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  have hz (c) : ((Z c).card : ℚ) ≤ bit (act e p c) + bit (act f l c) := by
    unfold Z
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    by_cases ha : act e p c <;> by_cases hb : act f l c <;> norm_num [ha,hb]
  have hh := expect_le_expect (s := univ) fun c _ => hz c
  rw [expect_add_distrib,show (𝔼 c, bit (act e p c)) = 1/4 from Requests.activation Q.triangle,
    show (𝔼 c, bit (act f l c)) = 1/4 from Requests.activation P.triangle] at hh
  rw [hq,card_singleton,Nat.cast_one]
  linarith only [hh]

end ShortDuo
end
end Tuza.ColorPlan
