import Tuza.OrdinaryCoordination

/-! # A common favorable draw for all designated purchases -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Requests
variable {U : Finset (Fin (singleCount F))} {p : ℝ}
abbrev SplitPurchase (V : Type*) := Purchase (ContactIndex V) V

theorem split_expectation (P : SplitPurchase V) :
    (Tuza.Requests.bill P : ℝ) =
    𝔼 s, (72 * (𝔼 c, ((P true s c).card : ℝ)) + 44 * (𝔼 c, ((P false s c).card : ℝ))) := by
  unfold Tuza.Requests.bill Tuza.Requests.price
  rw [branches (fun b => 𝔼 s, 𝔼 c, ((P b s c).card : ℚ))]
  rw [expect_add_distrib,← mul_expect,← mul_expect]
  simp [Fintype.expect_eq_sum_div_card]

theorem CanPay.share {X : C.RegularIndex} (H : X.CanPay {i} p)
    (U : Finset (Fin (singleCount F))) : X.CanShare U i p := by
  obtain ⟨A,ha,hq⟩ := H
  refine ⟨fun b _ c => A b c,?_,?_⟩
  · rw [split_expectation,Fintype.expect_const]
    exact hq
  intro K b σ c s T e k I hd hn hdis
  exact False.elim (ha K b σ c i (mem_singleton_self _) T e k I hd hn hdis)

include h

theorem settles {P : Fin (singleCount F) → SplitPurchase V} (H : ∀ i ∈ U, X.Agrees U i (P i))
    (s : Draw (ContactIndex V)) (K : C.BlockKit) (b : Bool) (σ : C.B → Fin 3)
    (c : V → Bool) (hu : i ∈ U) (A : C.Incidence (X.entry i) T e k)
    (hd : ¬C.Dispensable (X.entry i) T) (hn : ¬K.secured b σ c T) :
    ¬Disjoint T (combine U P b s c) := by
  intro hdis
  have away (i) (hi : i ∈ U) : Disjoint T (P i b s c) :=
    hdis.mono_right (subset_biUnion_of_mem (fun i => P i b s c) hi)
  obtain ⟨⟨j,hj,hne,hD,f,r,B⟩,hg⟩ := H i hu K b σ c s T e k A hd hn (away i hu)
  have hb := (H j hj K b σ c s T f r B hD hn (away j hj)).2
  have heq := X.split_opposite h A (X.incident_meets B) hne
  change allow .mutual (X.splitSide j T) b (s T) at hb
  rw [heq,mutual_exclusive] at hb
  exact hb hg

theorem simultaneous_pay (U : Finset (Fin (singleCount F))) (q : Fin (singleCount F) → ℝ)
    (H : ∀ i ∈ U, X.CanShare U i (q i)) : X.CanPay U (∑ i ∈ U, q i) := by
  unfold CanShare at H
  choose! P hP hp using H
  have hh : (Tuza.Requests.bill (combine U P) : ℝ) ≤ ∑ i ∈ U, q i := by
    have h' := (Rat.cast_le (K := ℝ)).mpr (bill_combine U P)
    rw [Rat.cast_sum] at h'
    exact h'.trans (sum_le_sum hP)
  rw [split_expectation] at hh
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty hh
  refine ⟨fun b c => combine U P b s c,?_,hs⟩
  intro K b σ c i hu T e k A hd hn
  exact X.settles h hp s K b σ c hu A hd hn

end
end Tuza.ColorPlan.RegularIndex
