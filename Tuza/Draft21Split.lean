import Tuza.Draft21Row

/-! Section 21, payment splits on one common family of random coordinates.
Two ordinary ends split equally. A doubled end keeps 30 quarters
and a large end keeps 24. Their opposite receives the complement. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


def share (n m : ℕ) : ℕ := if n < 36 then n else 72 - min 36 m

theorem share_le {n m : ℕ} (hn : 72 ≤ n+m) : share n m ≤ n := by
  unfold share
  split <;> omega

theorem share_eq {n m : ℕ} (hn : 72 ≤ n+m) : share n m + share m n = 72 := by
  unfold share
  split_ifs <;> omega

def Opposite (i : B) (T : Edges V) := ∃ j : B, j ≠ i ∧ ¬Disjoint T (X.entry j)

def shareAt (i : B) (T : Edges V) : ℕ :=
  if H : Opposite (X := X) i T then
    if T ∈ (A.row H.choose).requests then
      share (A.row i).offer.units (A.row H.choose).offer.units
    else 0
  else (A.row i).offer.units

omit [DecidableEq V] [Fintype V] in
theorem different (hne : j ≠ i) : j.val ≠ i.val := fun h => hne (Subtype.ext h)

theorem distinct (hne : j ≠ i) : X.entry j ≠ X.entry i :=
  fun hh => hne (Subtype.ext (X.entry.injective hh))

include h hi

theorem incidence (ht : T ∈ (A.row i).requests) :
    ∃ e r, C.Incidence (X.entry i) T e r := by
  have hd := (A.row i).duties T ht
  obtain ⟨R,hR,hn,hm⟩ := hd.duty.partner
  obtain ⟨_,_,_,J,rfl,_⟩ := hd.duty.contact h hi (X.entry_single i) hR hn hm
  exact ⟨_,_,J.incidence h.feasible⟩

theorem share_at (ht : T ∈ (A.row i).requests) (hne : j ≠ i) (hj : ¬Disjoint T (X.entry j)) :
    A.shareAt i T = if T ∈ (A.row j).requests then
      share (A.row i).offer.units (A.row j).offer.units else 0 := by
  obtain ⟨_,_,I⟩ := A.incidence h hi ht
  have H : Opposite (X := X) i T := ⟨j,hne,hj⟩
  have he : H.choose = j := Subtype.ext (X.other_unique h I H.choose_spec.2
    (different H.choose_spec.1) hj (different hne))
  rw [shareAt,dite_eq_left H,he]

theorem shared (ht : T ∈ (A.row i).requests) (hne : j ≠ i)
    (hu : T ∈ (A.row j).requests) :
    A.shareAt i T + A.shareAt j T = 72 ∧ A.shareAt i T ≤ (A.row i).offer.units := by
  have D := (A.row i).duties T ht
  have E := (A.row j).duties T hu
  have hh := D.compatible h hi E (X.entry_single i) (X.entry_single j) (distinct hne)
  rw [A.share_at h hi ht hne E.meets,A.share_at h hi hu hne.symm D.meets,
    ite_eq_left hu,ite_eq_left ht]
  exact ⟨share_eq hh,share_le hh⟩

theorem limit (ht : T ∈ (A.row i).requests) : A.shareAt i T ≤ (A.row i).offer.units := by
  by_cases H : Opposite (X := X) i T
  · obtain ⟨j,hn,hj⟩ := H
    by_cases hu : T ∈ (A.row j).requests
    · exact (A.shared h hi ht hn hu).2
    rw [A.share_at h hi ht hn hj,ite_eq_right hu]
    exact Nat.zero_le _
  rw [shareAt,dite_eq_right H]

def gate (i : B) (T : Edges V) : Gate (ContactIndex V) :=
  fractionGate T (X.splitSide i T) (A.shareAt i T)

theorem split (ht : T ∈ (A.row i).requests) (hne : j ≠ i)
    (hu : T ∈ (A.row j).requests) (s : Draw (ContactIndex V)) :
    A.gate i T true s ↔ ¬ A.gate j T true s := by
  obtain ⟨_,_,I⟩ := A.incidence h hi ht
  have hd := (A.row j).duties T hu
  have he := (A.shared h hi ht hne hu).1
  unfold gate
  rw [X.split_opposite h I hd.meets (different hne)]
  cases X.splitSide i T <;> simp [fractionGate] <;> omega

theorem gate_cost (ht : T ∈ (A.row i).requests) :
    units (A.gate i T) * (1/4) ≤ (A.row i).offer.price := by
  have hn := A.limit h hi ht
  rw [gate,fraction_amount _ _ (hn.trans (A.row i).offer.policy.valid),Offer.price]
  linarith only [show ((A.shareAt i T : ℕ):ℚ) ≤ (A.row i).offer.units by exact_mod_cast hn]

end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
