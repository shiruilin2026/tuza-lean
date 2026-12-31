import Tuza.Direct16Offers

/-! ## §16. Using transfers and the 72 equiprobable outcomes at a contact -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow

open Credits (bit)
open Credits.Priority

variable {gates : Head16 V} {debit : Edges V → ℚ} {I : Finset (Edges V)}
    {n : ℕ} {Q : Fin 72 → Prop}

include h in
theorem demand_eq16 (hf : f ∈ X.entry i) (ht : T ∈ C.basicTriangles f) :
    A.demand16 T = f := by
  have he : f = A.short ∨ f = A.long := by
    rw [A.atSite,book_sides,mem_insert,mem_insert,mem_singleton] at hf
    refine hf.resolve_left ?_
    rintro rfl
    exact notMem_empty _ (A.sizes.gap ▸ ht)
  rcases he with rfl|rfl
  · exact ite_eq_right (disjoint_right.mp (A.sides_disjoint h) ht)
  exact ite_eq_left ht

variable {A}
namespace Offer16

theorem free (hc : ¬X.ToRegular i T) (hd : debit T = 0) :
    tariff16 debit X i T ≤ 0 := by
  simp [tariff16,designationFee,hc,hd]

theorem ordered (hd : debit T ≤ 1) (hh : ∀ w s, ¬gates T w s) :
    A.Offer16 gates debit T := by
  apply paid _ hh
  unfold tariff16 designationFee
  split <;> norm_num <;> linarith only [hd]

theorem transfer (hn : ¬A.paired16 T) (hc : tariff16 debit X i T ≤ A.limit16 T)
    (hh : ∀ w s, ¬gates T w s) : A.Offer16 gates debit T := by
  apply single hn
  change tariff16 debit X i T + 18 * chance16 (gates T) ≤ _
  simpa only [noGate16 hh,mul_zero,add_zero] using hc

theorem priority (hc : tariff16 debit X i T ≤ 0) (hne : p ≠ A.demand16 T)
    (hg : ∀ w s, gates T w s → key w.1 p < key w.1 (A.demand16 T)) :
    A.Offer16 gates debit T :=
  .test hc (.priority p hne hg)

theorem coordinate (hc : tariff16 debit X i T ≤ 0) (hg : ∀ w s, gates T w s → Q (s T))
    (hQ : (𝔼 t, bit (Q t)) * 18 ≤ A.limit16 T)
    (he : A.paired16 T → (𝔼 t, bit (Q t)) ≤ 11/24) : A.Offer16 gates debit T := by
  by_cases hp : A.paired16 T
  · exact .test hc (.subset Q (he hp) hg)
  apply single hp
  change tariff16 debit X i T + 18 * chance16 (gates T) ≤ _
  have hh := monotone16 (E := gates T) (H := subset16 T Q) hg
  rw [subset_mean16] at hh
  linarith only [hQ,hh,hc]

theorem below_cut (hc : tariff16 debit X i T ≤ 0) (hg : ∀ w s, gates T w s → (s T).val < n)
    (hn : n ≤ 72) (hQ : (n : ℚ) / 4 ≤ A.limit16 T) (he : A.paired16 T → n ≤ 33) :
    A.Offer16 gates debit T := by
  refine coordinate (Q := fun t => t.val < n) hc hg ?_ ?_
  · rw [below hn]
    linarith only [hQ]
  intro hp
  have hh : (n : ℚ) ≤ 33 := by exact_mod_cast he hp
  rw [below hn]
  linarith only [hh]

theorem above_cut (hc : tariff16 debit X i T ≤ 0) (hg : ∀ w s, gates T w s → n ≤ (s T).val)
    (hn : n ≤ 72) (hQ : (72 - (n : ℚ)) / 4 ≤ A.limit16 T) (he : A.paired16 T → 39 ≤ n) :
    A.Offer16 gates debit T := by
  refine coordinate (Q := fun t => ¬ t.val < n) hc (fun w s h => not_lt.mpr (hg w s h)) ?_ ?_
  · simp only [bit_inverse,expect_sub_distrib,Fintype.expect_const,below hn]
    linarith only [hQ]
  intro hp
  have hh : (39 : ℚ) ≤ n := by exact_mod_cast he hp
  simp only [bit_inverse,expect_sub_distrib,Fintype.expect_const,below hn]
  linarith only [hh]

theorem request (hc : tariff16 debit X i T ≤ 0) (hg : ∀ w s, gates T w s → n ≤ (s T).val)
    (hn : 36 ≤ n) (he : A.paired16 T → 39 ≤ n) : A.Offer16 gates debit T := by
  by_cases hh : n ≤ 72
  · have hn' : (36 : ℚ) ≤ n := by exact_mod_cast hn
    exact above_cut hc hg hh (by linarith only [hn',A.nine16 T]) he
  exact .paid (hc.trans (by norm_num)) (fun w s hg' => by
    have := hg w s hg'
    have := (s T).isLt
    omega)

theorem half (hc : tariff16 debit X i T ≤ 0) (hg : ∀ w s, gates T w s → (s T).val < 36)
    (hn : ¬A.paired16 T) : A.Offer16 gates debit T :=
  below_cut hc hg (by decide) (by norm_num; exact A.nine16 _) (fun h => (hn h).elim)

theorem doubled (hc : tariff16 debit X i T ≤ 0) (hg : ∀ w s, gates T w s → (s T).val < 42)
    (hn : ¬A.paired16 T) (hq : 43/4 ≤ A.limit16 T) : A.Offer16 gates debit T :=
  below_cut hc hg (by decide) (by norm_num; linarith only [hq]) (fun h => (hn h).elim)

theorem large (hc : tariff16 debit X i T ≤ 0) (hg : ∀ w s, gates T w s → (s T).val < 48)
    (hn : ¬A.paired16 T) (hq : 12 ≤ A.limit16 T) : A.Offer16 gates debit T :=
  below_cut hc hg (by decide) (by norm_num; exact hq) (fun h => (hn h).elim)

end Offer16

include h hi in
theorem offered16 (A : X.MultipleRow i) (he : A.eligible16) (hI : I ⊆ A.receive16)
    (D : ∀ T ∈ A.ask16, A.Offer16 gates debit T) :
    Nonempty (A.Receipt16 K P gates debit I) :=
  A.pay16 h hi K P he (Offer16.terms h hi he hI D)


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
