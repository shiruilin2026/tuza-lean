import Tuza.LocalSingles
import Tuza.PoolRemainder

/-! # Itemized charges for purchases using block choices

A tally is attached to the actual purchase for every auxiliary draw.
Its expectation is additive, including when two purchases overlap.
Only its heads component must depend on boundedly many cut bits per term.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut Tickets
open Tuza.Requests (act act_local crossing)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


abbrev MarkTally (C : ColorPlan G F) := Bool → (C.B → Fin 3) → (V → Bool) → ℝ

def tallyWeight (C : ColorPlan G F) (a : C.MarkTally) : ℝ :=
  72 * (𝔼 c, 𝔼 σ, a true σ c) + 44 * (𝔼 c, 𝔼 σ, a false σ c)

structure MarkBound (C : ColorPlan G F) (A : C.MarkBuy) (a : C.MarkTally)
    (d : ℕ) (n : ℝ) : Prop where
  upper : ∀ b σ c, ((A b σ c).card : ℝ) ≤ a b σ c
  terms : ∀ σ, Cut.IntegerBill d n (fun x => a true σ (Cut.color x))

namespace MarkBound

variable {ι : Type*} [Fintype ι] {A B : C.MarkBuy} {α β : C.MarkTally}
  {d l : ℕ} {n m : ℝ}

theorem exact_size (H : ∀ σ, Cut.Reads d (fun c => (A true σ c).card)) :
    C.MarkBound A (fun b σ c => (A b σ c).card) d 1 :=
  ⟨fun _ _ _ => le_rfl, fun σ => Cut.IntegerBill.natural (H σ)⟩

theorem of_counts {u : (C.B → Fin 3) → (V → Bool) → ℝ}
    (H : ∀ σ, Cut.Counts d n (A true σ) (u σ)) :
    C.MarkBound A (fun b σ c => if b then u σ c else (A false σ c).card) d n :=
  ⟨by rintro (_|_) σ c <;> first | exact le_rfl | exact (H σ).upper c, fun σ => (H σ).terms⟩

theorem relax (H : C.MarkBound A α d n) (hd : d ≤ l) (hn : n ≤ m) :
    C.MarkBound A α l m := ⟨H.upper, fun σ => (H.terms σ).relax hd hn⟩

theorem union (H : C.MarkBound A α d n) (J : C.MarkBound B β l m) :
    C.MarkBound (fun b σ c => A b σ c ∪ B b σ c) (fun b σ c => α b σ c + β b σ c)
      (max d l) (n + m) := by
  refine ⟨fun b σ c => ?_, fun σ => (H.terms σ).add (J.terms σ)⟩
  exact le_trans (by exact_mod_cast card_union_le (A b σ c) (B b σ c))
    (add_le_add (H.upper b σ c) (J.upper b σ c))

theorem pack {Y : ι → C.MarkBuy} {u : ι → C.MarkTally} {N : ι → ℝ}
    (H : ∀ i, C.MarkBound (Y i) (u i) d (N i)) :
    C.MarkBound (MarkBuy.pack Y) (fun b σ c => ∑ i, u i b σ c) d (∑ i, N i) := by
  refine ⟨fun b σ c => ?_, fun σ => ?_⟩
  · refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => (H i).upper b σ c))
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  classical
  have aux (S : Finset ι) : Cut.IntegerBill d (∑ i ∈ S, N i)
      (fun x => ∑ i ∈ S, u i true σ (Cut.color x)) := by
    induction S using Finset.induction_on with
    | empty => simpa using Cut.IntegerBill.zero (Fintype.card V) d
    | @insert i S hi ih =>
      simpa only [sum_insert hi, max_self] using ((H i).terms σ).add ih
  exact aux univ

theorem accounts (H : C.MarkBound A α d n) (X : C.RegularIndex) :
    X.Accounts (X.asExtra A) (fun _ _ σ b c => α b σ c) :=
  fun _ _ σ b c => H.upper b σ c

theorem local_amount (H : C.MarkBound A α d n) (X : C.RegularIndex) :
    X.LocalAmount (fun _ _ σ b c => α b σ c) d n :=
  fun _ _ σ => H.terms σ

end MarkBound

variable (C) {ι : Type*} [Fintype ι]

theorem tally_exact (A : C.MarkBuy) :
    C.tallyWeight (fun b σ c => (A b σ c).card) = (markBill (C := C) A : ℝ) := by
  simp [tallyWeight, markBill, Fintype.expect_eq_sum_div_card]

theorem tally_bound (A : C.MarkBuy) (u : C.MarkTally) {d : ℕ} {n : ℝ}
    (H : C.MarkBound A u d n) : (markBill (C := C) A : ℝ) ≤ C.tallyWeight u := by
  rw [← C.tally_exact]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ =>
      expect_le_expect fun σ _ => H.upper true σ c) (by norm_num))
    (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ =>
      expect_le_expect fun σ _ => H.upper false σ c) (by norm_num))

theorem tally_add (a b : C.MarkTally) :
    C.tallyWeight (fun i σ c => a i σ c + b i σ c) = C.tallyWeight a + C.tallyWeight b := by
  simp only [tallyWeight, expect_add_distrib]
  ring

theorem tally_sum (a : ι → C.MarkTally) :
    C.tallyWeight (fun b σ c => ∑ i, a i b σ c) = ∑ i, C.tallyWeight (a i) := by
  simp only [tallyWeight, sum_add_distrib, ← mul_sum, ← expect_sum_comm]

theorem tally_total (X : C.RegularIndex) (P : X.Plans) (a : C.MarkTally) :
    X.totalCharge P (fun _ _ σ b c => a b σ c) = C.tallyWeight a := by
  simp only [RegularIndex.totalCharge, Fintype.expect_const, ← sum_mul, P.law_total, one_mul]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, expect_comm, expect_comm _ _ (fun σ c =>
    a false σ c)]
  rfl

end
end Tuza.ColorPlan
