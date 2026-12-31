import Tuza.SpecialRule
import Tuza.FinalOmissions

/-!
# Combining special-base savings with deterministic omissions

The special bases are counted on the cut side only, so these savings
are compatible with arbitrary valid repairs in the deterministic cover.
-/

namespace Tuza.NormalBlocks
open Finset Components Credits

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B)

variable (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (A : Sources G O) (hr : C.release = (supplement G O).image A.source)

include N hb hm hr

/-- Combine the special-base cut with arbitrary valid repairs. -/
theorem special_repairs_thirteen (R : Repairs G (B ∪ O)) :
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card + C.specialSingles.card +
      R.omitEdges.card ≤ 13 * packingNumber G + R.buy.card := by
  have hcut := N.special_all C hb hm A hr
  have hrep := R.six N.optimal
  have hcard : (B ∪ O).card ≤ packingNumber G :=
    N.optimal.feasible.card_le_nu (triangles_triple G)
  rw [deficit_eq N.optimal]
  unfold packingNumber at *
  omega

/-- The threshold with purchases moved to the left avoids truncated
subtraction in the net gain. -/
theorem special_bound49_repairs (R : Repairs G (B ∪ O))
    (hs : 3 * packingNumber G + 4 * R.buy.card ≤
      4 * (7 * deficit (triangles G) + (supplement G (B ∪ O)).card + C.specialSingles.card + R.omitEdges.card)) :
    20 * coveringNumber G ≤ 49 * packingNumber G := by
  have := N.special_repairs_thirteen C hb hm A hr R
  omega

variable {s : ℕ} {U : Finset (Fin s)} (unused : U → Sym2 V)
    (hinj : Function.Injective unused) (ho : ∀ i, unused i ∈ core (B ∪ O))

include hinj ho

/-- Any rounded plan on the actual exposed triangles gives a bound.
The row description specifies which omission and which two purchases
occur on each triangle. -/
theorem special_plan_thirteen
    {a : exposedRows G (B ∪ O) unused → U}
    {b c : exposedRows G (B ∪ O) unused → Sym2 V}
    (P : RegularPlan a b c) (he : ∀ r, r.val = {unused (a r),b r,c r}) :
    5 * (coveringNumber G : ℝ) + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card + C.specialSingles.card +
      (∑ i, (1 - P.p i)) ≤ 13 * (packingNumber G : ℝ) := by
  let L : RepairLists G (B ∪ O) a b c :=
    ⟨unused,hinj,ho,∅,∅,empty_subset _,fun _ => notMem_empty _,by
      intro T ht hh hd hs
      rw [union_empty] at hd
      let r : exposedRows G (B ∪ O) unused := ⟨T,mem_filter.mpr ⟨ht,hh,hd,hs⟩⟩
      right
      refine ⟨r,?_⟩
      change unused (a r) ∈ r.val ∧ b r ∈ r.val ∧ c r ∈ r.val
      rw [he r]
      simp⟩
  have hsave : (∑ i, (1 - P.p i)) ≤ (P.omitted.card : ℝ) - P.bought.card := P.saving
  have hcost := (Nat.cast_le (α := ℝ)).mpr (N.special_repairs_thirteen C hb hm A hr (L.repairs P))
  simp only [RepairLists.repairs,L,union_empty,card_image_of_injective _ hinj,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hcost
  linarith only [hcost,hsave]

/-- Existence for every injective list of candidate omissions in the core.
No additional restrictions on the two purchase edges are needed. -/
theorem special_omission_thirteen :
    let T := exposedRows G (B ∪ O) unused
    ∃ (a : T → U) (b c : T → Sym2 V) (P : RegularPlan a b c),
      (∀ r : T, r.val = {unused (a r),b r,c r}) ∧
      5 * (coveringNumber G : ℝ) + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card + C.specialSingles.card +
        (∑ i, (1 - P.p i)) ≤ 13 * (packingNumber G : ℝ) := by
  obtain ⟨a,b,c,_,_,_,_,he,⟨P⟩⟩ := regular_repairs (G := G) unused hinj ho
  exact ⟨a,b,c,P,he,N.special_plan_thirteen C hb hm A hr unused hinj ho P he⟩

/-- Total savings of three quarters of the packing number suffice for
the coefficient 49/20. -/
theorem special_bound49_omission
    {a : exposedRows G (B ∪ O) unused → U}
    {b c : exposedRows G (B ∪ O) unused → Sym2 V}
    (P : RegularPlan a b c) (he : ∀ r, r.val = {unused (a r),b r,c r})
    (hs : 3 * (packingNumber G : ℝ) ≤
      4 * (7 * (deficit (triangles G) : ℝ) + (supplement G (B ∪ O)).card + C.specialSingles.card +
        ∑ i, (1 - P.p i))) :
    20 * coveringNumber G ≤ 49 * packingNumber G := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [N.special_plan_thirteen C hb hm A hr unused hinj ho P he,hs]

end Tuza.NormalBlocks
