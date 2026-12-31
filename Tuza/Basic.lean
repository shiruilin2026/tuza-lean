import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union

/-! The triangle hypergraph, with the edges of the graph as its ground set.
A packing is a subfamily. A cover is a set of ground elements. -/
namespace Tuza

variable {E : Type*} [DecidableEq E]

def IsPacking (H P : Finset (Finset E)) : Prop :=
  P ⊆ H ∧ (P : Set (Finset E)).Pairwise Disjoint

def IsCover (H : Finset (Finset E)) (C : Finset E) : Prop :=
  ∀ T ∈ H, ∃ e ∈ T, e ∈ C

def TripleSystem (H : Finset (Finset E)) : Prop := ∀ T ∈ H, T.card = 3

omit [DecidableEq E] in
theorem empty_packing (H : Finset (Finset E)) : IsPacking H ∅ := by
  simp [IsPacking]

private theorem packing_max (H : Finset (Finset E)) :
    ∃ P, IsPacking H P ∧ ∀ Q, IsPacking H Q → Q.card ≤ P.card := by
  classical
  let F := H.powerset.filter (IsPacking H)
  have mem (Q : Finset (Finset E)) : Q ∈ F ↔ IsPacking H Q := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  obtain ⟨P, hp, hmax⟩ := F.exists_max_image Finset.card
    ⟨∅, (mem _).mpr (empty_packing H)⟩
  exact ⟨P, (mem _).mp hp, fun Q hQ => hmax Q ((mem _).mpr hQ)⟩

noncomputable def nu (H : Finset (Finset E)) : ℕ :=
  (Classical.choose (packing_max H)).card

theorem exists_packing (H : Finset (Finset E)) :
    ∃ P, IsPacking H P ∧ P.card = nu H :=
  ⟨_, (Classical.choose_spec (packing_max H)).1, rfl⟩

theorem IsPacking.card_le {H P : Finset (Finset E)} (h : IsPacking H P) :
    P.card ≤ nu H :=
  (Classical.choose_spec (packing_max H)).2 P h

end Tuza
