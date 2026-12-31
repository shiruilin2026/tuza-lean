import Tuza.Draft22Classes

/-! # End of §§22–23 in the notation of the manuscript

The statements for the list classes need only the geometric hypotheses.
For arbitrary lists the simultaneous purchase of the remaining rows
is still an explicit hypothesis. -/
namespace Tuza.NormalBlocks
open Finset Components Sym2 ColorPlan.RegularIndex.Draft14
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B)
    {C : ColorPlan G (B ∪ O)} (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hr : C.release.card = (supplement G O).card) (hi : C.DistinctInputs)
    (X : C.RegularIndex)
include N hb hm hr hi

/-- This construction does not assume any costs or any schedules. -/
theorem list_comparison [Nonempty V] (H : isolatedLists X ∨ primeLists X) :
    DraftResults G (B ∪ O) 21 18 (retained22 O B X) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  have ha := lists X N.optimal hi K P H
  have hx := N.draft23 hb hm hr hi K X P ha
  norm_num at hx
  exact hx

theorem list_bound [Nonempty V] (H : isolatedLists X ∨ primeLists X) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G :=
  (N.list_comparison hb hm hr hi X H).target

/-- Full comparison when the list of later customers is empty. -/
theorem initial_classes [Nonempty V] (he : late X = ∅) :
    DraftResults G (B ∪ O) 19 15 (retained22 O B X) := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  have hx := N.draft23 hb hm hr hi K X P (no_late X N.optimal hi K P he)
  norm_num at hx
  exact hx

/-- Remaining joint purchase, after the reductions in §§14–21.
The constants here are independent of the sizes of the lists. -/
theorem from_joint {d : ℕ} {p : ℝ} (K : C.BlockKit) (P : X.Plans)
    (L : C.KLabels X.shortMembers) (U : Supply (B ∪ O))
    (hu : Sufficient X (early X) U) (ha : Joint X K P L U d p) :
    DraftResults G (B ∪ O) (max 17 d) (12+p) (retained22 O B X) := by
  have hx := N.draft23 hb hm hr hi K X P (shared X N.optimal hi K P L U hu ha)
  rw [← max_assoc,show max 2 17 = 17 by decide,show (6:ℝ)+(6+p) = 12+p by ring] at hx
  exact hx

theorem manuscript_estimate {d : ℕ} {p : ℝ} (K : C.BlockKit) (P : X.Plans)
    (L : C.KLabels X.shortMembers) (U : Supply (B ∪ O))
    (hu : Sufficient X (early X) U) (ha : Joint X K P L U d p) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      retained22 O B X ≤ 392 * (packingNumber G : ℝ) :=
  (N.from_joint hb hm hr hi X K P L U hu ha).bills.estimate

theorem manuscript_bound {d : ℕ} {p : ℝ} (K : C.BlockKit) (P : X.Plans)
    (L : C.KLabels X.shortMembers) (U : Supply (B ∪ O))
    (hu : Sufficient X (early X) U) (ha : Joint X K P L U d p) :
    20 * coveringNumber G ≤ 49 * packingNumber G :=
  (N.from_joint hb hm hr hi X K P L U hu ha).main

end
end Tuza.NormalBlocks
