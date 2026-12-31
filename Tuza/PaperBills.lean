import Tuza.DuoNoBookResults

/-! # Explicit local bills in the comparison of §§22–23

An excess of zero is the target of the manuscript. The two random bills
are actual covers at every bit string. Auxiliary choices have already
been fixed by averaging, so one auxiliary outcome suffices.
-/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

variable {F : GroupFamily (Sym2 V)} {z : ℝ}

def PaperBills (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (z : ℝ) : Prop :=
  ∃ (D : PaidCover (triangles G))
    (U : Bool → Fin 1 → Signs.Cube (Fintype.card V) → PaidCover (triangles G)),
    (∀ i, PaidHeads F 21 11 (U true i)) ∧
    (∀ i b, 3 * (packingNumber G : ℝ) ≤ (U true i (fun _ => b)).bill) ∧
    44 * D.bill + 72 * meanBill (a := 0) (U true) + 44 * meanBill (a := 0) (U false) +
      128 * (deficit (triangles G) : ℝ) ≤ 392 * (packingNumber G : ℝ) + z

namespace PaperBills

theorem mono {y : ℝ} (H : PaperBills G F z) (h : z ≤ y) : PaperBills G F y := by
  obtain ⟨D,U,hl,hc,ht⟩ := H
  exact ⟨D,U,hl,hc,ht.trans (add_le_add le_rfl h)⟩

theorem estimate (H : PaperBills G F z) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) ≤
      392 * (packingNumber G : ℝ) + z := by
  obtain ⟨D,U,_,_,ht⟩ := H
  rw [coveringNumber]
  linarith only [ht,D.lower,meanBill_lower (a := 0) (U true),meanBill_lower (a := 0) (U false)]

theorem target (H : PaperBills G F 0) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [H.estimate]

theorem savings (h : IsOptimal (triangles G) F) (H : PaperBills G F 0) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G F) ≤ 49 * (packingNumber G : ℝ) := by
  have ha : 20 * coveringNumber G ≤ 49 * packingNumber G :=
    (Nat.le_add_right _ _).trans H.target
  obtain ⟨D,U,hl,_,ht⟩ := H
  have hg : (coveringNumber G : ℝ) + bonus G F 21 11 ≤ meanBill (a := 0) (U true) :=
    le_expect univ_nonempty fun i _ => (hl i).sharp_gain h ha
  have hb : 9 * bonus G F 21 11 = max (9 * eta 21 * Real.sqrt (packingNumber G))
      (spreadConstant 21 11 * supportRadius G F) := by
    unfold bonus spreadConstant
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9),← mul_assoc,← mul_assoc]
  rw [← hb]
  have hd : (coveringNumber G : ℝ) ≤ D.bill := D.lower
  have hy : (coveringNumber G : ℝ) ≤ meanBill (a := 0) (U false) := meanBill_lower _
  linarith only [ht,hg,hd,hy]
end PaperBills
end
end Tuza
