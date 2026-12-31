import Tuza.UnsharedPaired
import Tuza.LongObligation

/-! # Lemma 15.1, unshared contacts between long demands -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

/-- The original short-spoke case has no off-long addition.
The short demand k is the one carrying the unique short contact. -/
def OriginalShort (C : ColorPlan G F) (T : Finset (Sym2 V)) (g k : Sym2 V) : Prop :=
  (∀ p ∈ T, p ≠ g → p ≠ k → C.basicTriangles p = ∅) ∧
  (∀ p ∈ T, p ≠ g → C.baseTriangles p = ∅)

/-- The three kinds of opposing endpoint in §15.1.
An issuing giant with only marked additions has already paid. -/
def LongEndpoint (C : ColorPlan G F) (T : Finset (Sym2 V)) (g k b s t : Sym2 V)
    (j : PageGroup (Sym2 V)) : Prop :=
  (C.OriginalShort T g k ∧ s ≠ t) ∨ C.PairedShortKeys T g s ∨
  ((∃ n, C.Giant T g k n b s j) ∧ (s = t → ¬ C.MarkedAdditions T g))

theorem ShortSpoke.of_giant_endpoint (B : C.Giant T g k n b s j)
    (hs : s = t → ¬ C.MarkedAdditions T g) : C.LongEndpoint T g k b s t j :=
  .inr (.inr ⟨⟨_, B⟩, hs⟩)

include h in
theorem paired_keys_of_tips (ht : {tri y u w} ∈ F)
    (hx : C.HasBasicTip y u z) (hy : C.HasBasicTip y w z) :
    C.PairedShortKeys (tri y u w) s(u, w) s(y, z) := by
  obtain ⟨X, Y⟩ := C.fan_basic_keys h ht hx hy
  intro p hp hne
  rw [book_sides, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|hp
  · exact X
  · exact Y
  exact (hne hp).elim

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (B : C.ShortSpoke T g k b s j)
    (hrt : r ≠ t) (hlt : l ≠ t)
include J h

theorem not_obligated (hne : ¬ C.Obligation g s {f, g, t}) : s ≠ t := by
  rintro rfl
  exact hne (.inr ⟨C.mem_basicTriangles.mpr ⟨J.contact, _, C.single_nonbase h.feasible
    J.left J.first, s, J.outer, insert_comm _ _ _⟩, by simp⟩)

include A U hrt hlt hinj

theorem cannot_issue (D : C.Giant T g k n b t j) : C.MarkedAdditions T g := by
  by_contra H
  obtain ⟨_, _, _, _, R, hv⟩ := side_of_not_marked H
  have W := J.flip
  obtain ⟨u, v, w, x, y, rfl, rfl, rfl, rfl, rfl, hn⟩ := W.shape h.feasible
  obtain ⟨_, X, _, he, hh⟩ := W.issued_giant h hinj D hn R hv A hrt
  have ht : s(v, w) ∈ ({p, q, l} : Finset (Sym2 V)) := by
    rw [(hh _ U.edge U.other _ U.member).2, he, book_sides]
    simp [Sym2.eq_swap (a := v) (b := w)]
  rw [mem_insert, mem_insert, mem_singleton] at ht
  exact ht.elim (fun heq => J.outer (mem_union_left _ (IsFeasible.single_sub J.left
    (heq.symm ▸ U.edge)))) fun hh => hh.elim
      (fun heq => U.contact.avoid_outer J.outer heq.symm) (fun heq => hlt heq.symm)

include B in
/-- The paired case is excluded. The second alternative has cardinality
at most one by SameShort.count and excludes every exterior long base. -/
theorem unshared_long (hl : l ∉ extended G F) (H : C.LongEndpoint T g k b s t j) :
    ¬ C.PairedShortKeys T g s ∧
      ((C.OriginalShort T g k ∧ s = l) ∨ (s = r ∧ C.SameShort f g k r b d)) := by
  have hM : ¬ C.PairedShortKeys T g s := fun hh => J.no_paired h A hrt hh U hlt B
  refine ⟨hM, ?_⟩
  by_cases hs : s = r
  · subst s
    exact .inr ⟨rfl, J.unshared_same h hinj A U hrt hlt hl B⟩
  rcases H with ⟨H, hst⟩|H|⟨⟨_, D⟩, H⟩
  · exact .inl ⟨H, (J.unshared_different h A U B hrt hlt hst (Ne.symm hs)).symm⟩
  · exact (hM H).elim
  by_cases hst : s = t
  · subst s
    exact (H rfl (J.cannot_issue h hinj A U hrt hlt D)).elim
  exact (hs (J.equal_red h A D hrt hst).symm).elim

end PriorityJoin
end Tuza.ColorPlan
