import Tuza.ShortMarkClaim
import Tuza.DuoOutcome

/-! # A single short request and an exterior base, sharing a demand or a red edge -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests
open scoped Classical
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

open Credits (halfPow)


theorem prime_purchase (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (hu : U ⊆ C.fullTriangles e) :
    ∃ Z : (V → Bool) → Edges V, Cut.Reads 21 Z ∧
      (𝔼 c, ((Z c).card : ℚ)) ≤ rate U.card ∧
      ∀ (K : C.BlockKit) coin σ c T, T ∈ U → ¬K.secured coin σ c T → ¬Disjoint T (Z c) := by
  have hb (T : U) : ∃ p ∈ T.val, C.Trial e p := by
    obtain ⟨T, ht⟩ := T
    obtain ⟨ht, p, hp, r, hr, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    exact ⟨p, by simp, hp, r, hr, ht⟩
  choose p hm hp using hb
  let A := univ.image p
  have D : C.Tests e A := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact hp x
  have hA : A.card ≤ U.card := card_image_le.trans (by simp)
  refine ⟨onDemand e A, D.demand_local.mono (by decide), ?_, ?_⟩
  · exact (onDemand_mean D hf (hf.occupied_edges (IsFeasible.single_sub hs he))).trans
        (duo_rate hA)
  intro K coin σ c T ht hn
  have ht' : e ∈ T := by
    obtain ⟨_, _, _, _, _, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    simp
  have he' : Cut.same c e = false := Bool.eq_false_iff.mpr
    (fun hh => hn ⟨e, ht', .inl ⟨C.single_edge_blue hf hs he, hh⟩⟩)
  have hx : ¬Pass e A c := fun H => hn ⟨_, hm ⟨T, ht⟩, .inl
    ⟨(hp ⟨T, ht⟩).blue, H.2 _ (mem_image_of_mem _ (mem_univ _))⟩⟩
  exact not_disjoint_iff.mpr ⟨e, ht', by simp [onDemand, he', hx]⟩


structure PrimeRule (C : ColorPlan G F) (S T W : Edges V) (e f r : Sym2 V) : Prop where
  single : {S} ∈ F
  long : e ∈ S
  short : f ∈ S
  primary : T ∈ C.basicTriangles f
  partner : SinglePartner F S T
  light : C.LightEligible S W
  payment : C.PayTogether T W r
  complete : ∀ ⦃R g k⦄, C.Incidence S R g k → g = e ∨ R = T ∨ R = W

namespace PrimeRule
variable (D : C.PrimeRule S T W e f r)
include D h

theorem light_plan (K : C.BlockKit) {p : ℚ}
    (hp : 116 * rate (C.fullTriangles e).card + 93/4 + p ≤ 86) :
    K.DuoPlan S (halfRequest T) p := by
  obtain ⟨Z,hZ,hz,hc⟩ := prime_purchase (C := C) h.feasible D.single D.long (Subset.refl _)
  obtain ⟨X,Y,M⟩ := D.payment
  let E : Event V := fun c => X c ∨ Y c
  let A := fun c => if E c then ({r} : Edges V) else ∅
  have hm : mass E ≤ 3/8 := by
    have he : mass E + mass (fun c => X c ∧ Y c) = mass X + mass Y := by
      unfold mass
      rw [← expect_add_distrib,← expect_add_distrib]
      refine expect_congr rfl fun c _ => ?_
      by_cases hx : X c <;> by_cases hy : Y c <;> simp [E,Credits.bit,hx,hy]
    linarith only [he,M.rates.first,M.rates.second,M.rates.joint]
  have ha : (𝔼 c, ((A c).card : ℚ)) ≤ 3/8 := by
    refine le_trans (le_of_eq ?_) hm
    refine expect_congr rfl fun c _ => ?_
    by_cases he : E c <;> simp [A,he,Credits.bit]
  have ht : K.HomeCost S (44 * rate (C.fullTriangles e).card + 33/2) := by
    refine ⟨fun c _ => Z c ∪ A c,?_,?_⟩
    · intro c σ R g k I _ hn hd
      rcases D.complete I with rfl|rfl|rfl
      · exact hc K false σ c R I.full hn (hd.mono_right subset_union_left)
      · have he : E c := .inl ((M.need K false σ c).1 hn)
        exact disjoint_left.mp hd M.left (mem_union_right _ (by simp [A,he]))
      have he : E c := .inr ((M.need K false σ c).2 hn)
      exact disjoint_left.mp hd M.right (mem_union_right _ (by simp [A,he]))
    simp only [Fintype.expect_const]
    have hu : (𝔼 c, (((Z c ∪ A c).card) : ℚ)) ≤
        (𝔼 c, ((Z c).card : ℚ)) + 𝔼 c, ((A c).card : ℚ) := by
      rw [← expect_add_distrib]
      exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
    linarith only [hz,ha,hu]
  have hl : C.Lights S {W} 1 :=
    ⟨fun _ ht => (mem_singleton.mp ht).symm ▸ D.light,by simp⟩
  refine BlockKit.DuoPlan.lights (z := 72 * rate (C.fullTriangles e).card)
    h.feasible D.single ht hl Z hZ (mul_le_mul_of_nonneg_left hz (by norm_num)) ?_
    (by linarith only [hp])
  intro σ c R g k I hd hn hh
  rcases D.complete I with rfl|rfl|rfl
  · exact False.elim (hc K true σ c R I.full hn hh)
  · exact .inr ⟨rfl,rfl⟩
  exact .inl (mem_singleton_self _)

end PrimeRule
end
end Tuza.ColorPlan
