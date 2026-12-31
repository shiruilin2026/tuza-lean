import Tuza.Draft14Draws

/-! # §14. Summing the prices with the same auxiliary randomness as §§15 and 20 -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (U : Ω → Supply F)


include h hi in
theorem average (hu : MeanSupply X D U) (ho : D ⊆ X.outsideSites)
    (hd : ∀ i ∈ D, classOf X i) :
    ∃ (Q : Ω → X.Orders) (Y : Ω → Coin V → C.MarkBuy) (u : Ω → Coin V → C.MarkTally),
      (∀ w s, C.MarkBound (Y w s) (u w s) 12 D.card) ∧
      (𝔼 w, ((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w))) ≤ 86 * D.card ∧
      ∀ w, Boundary X D (U w) (Q w) (Y w) := by
  have hh (i : D) : MeanRow X P D U i := mean X h hi P D U hu i.property (hd i i.property)
  unfold MeanRow LocalConsent at hh
  choose Q p hp Y hy hl hc using hh
  let q (w : Ω) := ∑ i, (X.totalOrders P (Q i w) + (p i w : ℝ))
  have ha : (𝔼 w, q w) ≤ 86 * D.card := by
    unfold q
    rw [expect_sum_comm]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  suffices (∀ w, ∃ (R : X.Orders) (B : Coin V → C.MarkBuy) (v : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (B s) (v s) 12 D.card) ∧
      (𝔼 s, C.tallyWeight (v s)) + X.totalOrders P R ≤ q w ∧
      Boundary X D (U w) R B) by
    choose R B v hv ht hd using this
    exact ⟨R,B,v,hv,(expect_le_expect fun w _ => ht w).trans ha,hd⟩
  intro w
  let R (i : D) := Q i w
  unfold q
  let Z (s : Coin V) (i : D) : C.MarkBuy := fun b _ c => Y i w b s c
  let u (s : Coin V) (i : D) : C.MarkTally := fun b _ c => (Y i w b s c).card
  refine ⟨X.combineOrders R,fun s => MarkBuy.pack (Z s),
    fun s b σ c => ∑ i, u s i b σ c,?_,?_,?_⟩
  · intro s
    have hb (i : D) : C.MarkBound (Z s i) (u s i) 12 1 :=
      MarkBound.exact_size fun _ => (hl i w s).map Finset.card
    simpa using MarkBound.pack hb
  · have he (i : D) : (𝔼 s, C.tallyWeight (u s i)) ≤ (p i w : ℝ) := by
      simp only [u,tallyWeight,Fintype.expect_const,←split_expectation]
      exact Rat.cast_le.mpr (hy i w)
    have hs := sum_le_sum (s := univ) fun i _ => he i
    simp only [C.tally_sum,expect_sum_comm,sum_add_distrib]
    linarith only [hs,X.combineOrders_price P R]
  intro s K b σ c i hi' T e k I hn hm
  have miss (j : D) : Disjoint T (Y j w b s c) :=
    hm.mono_right (subset_biUnion_of_mem (fun j => Z s j b σ c) (mem_univ j))
  obtain ⟨ht,ha⟩ := hc ⟨i,hi'⟩ w K b σ c s T e k I hn (miss _)
  by_cases nr : X.ToRegular i T
  · exact .inl ⟨nr,X.fulfill_lift (B := R) ⟨i,hi'⟩ ha.1⟩
  obtain ⟨j,hj,hne,f,r,_,_,J⟩ := X.opposite_outside h I ht nr
  have hout : j ∉ D := by
    intro hj'
    have hx := (hc ⟨j,hj'⟩ w K b σ c s T f k J hn (miss _)).2
    exact no_pass_back X h D (U w) ho hi' hj' hne I J ha hx
  exact .inr ⟨ha.2.1,j,hj,hout,hne,⟨f,J⟩,
    external X h D (U w) I hout hne (X.incident_meets J) nr ha⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
