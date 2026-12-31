import Tuza.Direct20WireAvailable
import Tuza.Direct16Pair

/-! ## §22. Matching the Section 21 offers

At comparable prices the two ends use the common priority. A discount
uses exactly the permitted number of quarters of activation, with its
partner taking the remaining outcomes. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}


open Draft14 Draft14.Direct20 Draft19
namespace Groups



open MultipleRow
variable {o o' : Offer} {i' : Fin (singleCount F)}

namespace Stage21

theorem complement (hn : ¬ X.ToRegular i T) (hc : 72 ≤ o.units + o'.units) :
    (aboveAt T o.units).quote X i T o' := by
  have hu : o.units ≤ 72 := by cases o <;> decide
  have hh : chance16 (aboveAt T o.units).gate = 1 - (o.units : ℚ) / 72 := by
    change chance16 (subset16 T (fun t => o.units ≤ t.val)) = _
    rw [subset_mean16]
    simp only [←not_lt,bit_inverse,expect_sub_distrib,Fintype.expect_const,below hu]
    norm_num
  rw [Move.quote,hh]
  have hc' : (72:ℚ) ≤ o.units + (o'.units : ℚ) := by exact_mod_cast hc
  simp only [aboveAt,designationFee,hn,↓reduceIte,Offer.price]
  linarith only [hc']

theorem cut {A : C.DraftDuty (X.entry i) T o} {B : C.DraftDuty (X.entry i') T o'}
    {ha : Guard C (X.entry i) T o} {hb : Guard C (X.entry i') T o'}
    (hni : ¬X.ToRegular i T) (hnj : ¬X.ToRegular i' T) (hc : 72 ≤ o.units + o'.units) :
    Deal (.quote o A ha) (.quote o' B hb) := by
  refine ⟨belowAt T o.units,aboveAt T o.units,Stage16.quote_cut _ hni,complement hnj hc,
    by simp [belowAt,aboveAt],fun w s => ?_⟩
  exact lt_or_ge (s T).val o.units

variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (hl : i ∈ late X) (hl' : i' ∈ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) (he : T = {f,g,r})

include h hi J he

include hl hl' in
theorem quotes (A : C.DraftDuty (X.entry i) T o) (ha : Guard C (X.entry i) T o)
    (B : C.DraftDuty (X.entry i') T o') (hb : Guard C (X.entry i') T o') :
    Deal (.quote o A ha) (.quote o' B hb) := by
  subst T
  have hni := Stage16.outside h J hl'
  have hnj := Stage16.outside h J.flip hl
  rw [insert_comm] at hnj
  have hc := A.compatible h hi B J.left J.right (J.common h.feasible).ne.symm
  by_cases hq : 9 ≤ o.price ∧ 9 ≤ o'.price
  · have hne : f ≠ g := fun he => disjoint_left.mp (J.separate h.feasible)
      J.first (he.symm ▸ J.second)
    exact Stage16.compare hne (Stage16.quote_wins hni hne hq.1)
      (Stage16.quote_wins hnj hne.symm hq.2)
  by_cases ho : o.price < 9
  · exact cut hni hnj hc
  apply Deal.swap
  exact cut hnj hni (by rwa [add_comm])

include hl' in
theorem spare (A : C.DraftDuty (X.entry i) T o) (ha : Guard C (X.entry i) T o)
    (hd : C.Dispensable (X.entry i') T)
    (hb : ∃ e ∈ X.entry i', T ∈ C.basicTriangles e) :
    Deal (.quote o A ha) (.spare hd hb) := by
  have hn : o ≠ .standard := fun ho => ha ho _ _ _ _ J he hd
  have hp : 9 ≤ o.price :=
    le_of_not_gt fun ho => (A.cheap_protected h hi J he ho).1 hd
  have hq : 39/4 ≤ o.price := by
    revert hp hn
    cases o <;> decide +kernel
  subst T
  refine Stage16.transfer (q := 39/4) ?_ (.inl le_rfl)
  change (paid (39/4)).quote X i {f,g,r} o
  have hz : chance16 (paid (V := V) (39/4)).gate = 0 := noGate16 (fun _ _ => id)
  rw [Move.quote,hz]
  simpa [designationFee,Stage16.outside h J hl',paid] using hq

end Stage21

/-- Once the §15, §16, and special §17 ports have been dealt with,
only individual quotes and spare incidences remain. -/
theorem deal21 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {A : Port X i T} {B : Port X i' T} (hl : i ∈ late X) (hl' : i' ∈ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
    (he : T = {f,g,r}) (ha : A.active) (hb : B.active)
    (ha15 : ¬A.is15) (ha16 : ¬A.is16) (ha17 : ¬A.is17)
    (hb15 : ¬B.is15) (hb16 : ¬B.is16) (hb17 : ¬B.is17) : Deal A B := by
  cases A <;> simp only [Port.active,Port.is15,Port.is16,Port.is17,not_true_eq_false] at ha ha15 ha16 ha17
  · cases B <;> simp only [Port.active,Port.is15,Port.is16,Port.is17,not_true_eq_false] at hb hb15 hb16 hb17
    · exact Stage21.quotes h hi hl hl' J he _ _ _ _
    exact Stage21.spare h hi hl' J he _ _ _ _
  cases B <;> simp only [Port.active,Port.is15,Port.is16,Port.is17,not_true_eq_false] at hb hb15 hb16 hb17
  · exact (Stage21.spare h hi hl J.flip (he.trans (insert_comm ..)) _ _ _ _).swap
  exact False.elim ((J.common h.feasible).ne (assign h hi J.left J.right (by assumption) (by assumption)))

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
