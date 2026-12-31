import Tuza.LocalizedBills
import Tuza.CriticalResidue
import Tuza.CriticalDeletion

/-! # A necessary local obstruction in every normalized coloring -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr



variable [Nonempty V]

theorem page_count_estimate :
    640 * coveringNumber G + 512 * deficit (triangles G) +
      40 * X.pagePending.card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card ≤
      1568 * packingNumber G + 160 * X.costlyPages.card := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hh := (N.localized_bills hb hm X hi hr).estimate
  linarith only [hh,X.local_excess_bound]

theorem costly_obstruction (h : ¬Bound49 G) :
    32 + 512 * deficit (triangles G) +
      40 * X.pagePending.card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card ≤
      160 * X.costlyPages.card := by
  have := N.page_count_estimate hb hm X hi hr
  unfold Bound49 at h
  omega

theorem local_rounding (ha : 160 * X.costlyPages.card ≤
    31 + 40 * X.pagePending.card + X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  have := N.page_count_estimate hb hm X hi hr
  omega

end NormalBlocks

/-- A critical graph cannot have a sparse anchor region relative to the deficit. -/
theorem Critical49.anchor_count (h : Critical49 G) :
    4 + 64 * deficit (triangles G) ≤ 15 * nu (anchorRegion G) := by
  have := h.bad
  have := bound_anchor_region G
  omega

theorem Critical49.four_extend (h : Critical49 G) {A : PageGroup (Sym2 V)}
    (ha : IsPacking (triangles G) A) (hk : A.card ≤ 4) :
    ∃ Q, IsPacking (triangles G) Q ∧ Q.card = packingNumber G ∧ A ⊆ Q :=
  critical_extend_four h.bad h.smaller ha hk

theorem Critical49.hard_neighborhood (h : Critical49 G) {A : PageGroup (Sym2 V)}
    (ha : IsPacking (triangles G) A) (hne : A.Nonempty) {D : Edges V}
    (hc : ∀ U ∈ triangles G, Disjoint U D → ∀ T ∈ A, Disjoint T U) :
    49 * A.card < 20 * D.card :=
  critical_packing h.bad h.smaller ha hne hc

end
end Tuza
