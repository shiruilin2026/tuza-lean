import Tuza.CombinePermission

/-! # Merging the protection orders and the purchased sets (§17.2)

The orders are allowed to depend on the enabled sites. Duplicated
requests and repeated edge purchases cost at most the sum of local
charges. All expectations use the same draws across the sites. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

variable {ι : Type*} [Fintype ι]

namespace Requests
variable (D : ι → C.Requests e)

def collect : C.Requests e where
  both := univ.biUnion fun i => (D i).both
  heads := univ.biUnion fun i => (D i).heads
  bothTests := by
    constructor
    · intro f hf
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
      exact (D i).bothTests.trial f hi
    intro f hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    exact (D i).bothTests.single f hi
  headsTests := by
    constructor
    · intro f hf
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
      exact (D i).headsTests.trial f hi
    intro f hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    exact (D i).headsTests.single f hi

theorem collect_sub (b : Bool) (i : ι) : (D i).active b ⊆ (collect D).active b := by
  have h₁ : (D i).both ⊆ (collect D).both := subset_biUnion_of_mem (fun i => (D i).both) (mem_univ i)
  have h₂ : (D i).heads ⊆ (collect D).heads := subset_biUnion_of_mem (fun i => (D i).heads) (mem_univ i)
  cases b
  · exact h₁
  exact union_subset_union h₁ h₂

theorem collect_fee : (collect D).fee ≤ ∑ i, (D i).fee := by
  have h₁ := (Nat.cast_le (α := ℚ)).mpr (card_biUnion_le (s := univ) (t := fun i => (D i).both))
  have h₂ := (Nat.cast_le (α := ℚ)).mpr (card_biUnion_le (s := univ) (t := fun i => (D i).heads))
  rw [Nat.cast_sum] at h₁ h₂
  simp only [fee,collect,sum_add_distrib,← mul_sum]
  linarith only [h₁,h₂]

end Requests

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (Q : ι → X.Orders) (Y : ι → X.Extra)

def combineOrders : X.Orders := fun w s e => Requests.collect fun i => Q i w s e

def combineSets : X.Extra := fun w π σ b c => univ.biUnion fun i => Y i w π σ b c

theorem combineOrders_sub (i : ι) (w : X.sites → Bool) (s : X.sites) (e : Sym2 V) (b : Bool) :
    (Q i w s e).active b ⊆ (X.combineOrders Q w s e).active b :=
  Requests.collect_sub (fun i => Q i w s e) b i

theorem combineOrders_fee (s : X.sites) (w : X.sites → Bool) :
    X.fees (X.combineOrders Q) s w ≤ ∑ i, X.fees (Q i) s w := by
  cases hw : w s
  · simp [fees,hw]
  simp only [fees,hw,↓reduceIte]
  rw [sum_comm (s := univ) (t := X.demands s)]
  exact sum_le_sum fun e _ => Requests.collect_fee (fun i => Q i w s e)

theorem combineOrders_price :
    X.totalOrders P (X.combineOrders Q) ≤ ∑ i, X.totalOrders P (Q i) := by
  unfold totalOrders
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_le_sum
  intro s _
  unfold avgIn
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_le_sum
  intro w _
  rw [← mul_sum,← Rat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (X.combineOrders_fee Q s w)) (P.law_nonneg _)

theorem combineSets_price :
    X.outside P (X.combineSets Y) ≤ ∑ i, X.outside P (Y i) := by
  unfold outside
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_le_sum
  intro w _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (P.law_nonneg _)
  simp only [← expect_sum_comm]
  apply expect_le_expect
  intro π _
  apply expect_le_expect
  intro σ _
  rw [sum_add_distrib,← mul_sum,← mul_sum,← expect_sum_comm,← expect_sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  all_goals
    apply expect_le_expect
    intro c _
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le

theorem combined_charge :
    X.outside P (X.combineSets Y) + X.totalOrders P (X.combineOrders Q) ≤
      ∑ i, (X.outside P (Y i) + X.totalOrders P (Q i)) := by
  rw [sum_add_distrib]
  exact add_le_add (X.combineSets_price P Y) (X.combineOrders_price P Q)

end RegularIndex
end
end Tuza.ColorPlan
