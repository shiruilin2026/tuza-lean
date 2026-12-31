import Tuza.LocalLate
import Tuza.LocalSites
import Tuza.ScarcePolicy

/-! # Local witnesses from the late list bounds (§21)

A short list of size n gives a 3n-bit screen. Marks require no test
on heads. Large lists may instead use the Hall or designation payments.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Requests (act act_local crossing)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

theorem NamedHeads.of_lists (hf : IsFeasible (triangles G) F)
    (hc : S = {e, f, g}) :
    C.NamedHeads S ((C.basicTriangles e ∪ C.basicTriangles f ∪ C.basicTriangles g) ∪
      (C.exteriorBases e ∪ C.exteriorBases f ∪ C.exteriorBases g)) := by
  intro K σ c T p k I hn
  have hp := I.2.2.1
  rw [hc, mem_insert, mem_insert, mem_singleton] at hp
  rcases (I.at_outer hf hn).1 with H|H
  · have hh := I.basic H
    exact mem_union_left _ (by rcases hp with rfl|rfl|rfl <;> simp [hh])
  have hh := I.option H
  exact mem_union_right _ (by rcases hp with rfl|rfl|rfl <;> simp [hh])

theorem OneBasic.count (A : C.OneBasic e r) (hs : {S} ∈ F) (he : e ∈ S) :
    (C.basicTriangles e).card = 1 := by
  rw [← C.card_basicKeys hs he, A, card_singleton]

include h
theorem ShortDuo.named (D : C.ShortDuo S e f g r s) :
    ∃ U, C.NamedHeads S U ∧ U.card ≤ 2 + ((C.exteriorOptions e).card +
      (C.exteriorOptions f).card + (C.exteriorOptions g).card) := by
  refine ⟨_, NamedHeads.of_lists h.feasible (D.different_face h), ?_⟩
  rw [card_exteriorOptions D.single D.left, card_exteriorOptions D.single D.right,
    card_exteriorOptions D.single D.third]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [D.gap, union_empty]
    exact (card_union_le _ _).trans (by rw [D.count_first, D.swap.count_first])
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

theorem TripleOne.named (A : C.TripleOne S e f g r t)
    (hf : C.fullTriangles f = C.basicTriangles f) (hg : C.fullTriangles g = C.basicTriangles g)
    (ht : T ∈ C.basicTriangles f) (hn : ¬ SinglePartner F S T) :
    ∃ U, C.NamedHeads S U ∧ U.card ≤ 3 := by
  refine ⟨C.basicTriangles e ∪ C.basicTriangles f ∪ C.basicTriangles g, ?_, ?_⟩
  · intro K σ c W p k I hh
    have heq : S = {e, f, g} := (eq_of_subset_of_card_le
      (insert_subset A.long (insert_subset A.left (singleton_subset_iff.mpr A.right)))
      (by rw [triangles_triple G _ ((h.feasible.valid _ A.single).subset (mem_singleton_self _)),
        card_insert_of_notMem (by simp [A.ef, A.eg]), card_pair A.fg])).symm
    have hp := I.2.2.1
    rw [heq, mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · have hu : ∀ k, ¬C.BaseKey p k := by
        intro l hl
        have hL : l ∈ C.baseKeys p := C.mem_baseKeys.mpr hl
        have hc := card_pos.mpr (show (C.baseKeys p).Nonempty from ⟨l, hL⟩)
        rw [C.card_baseKeys h A.single A.long, A.no_long_base h ht hn] at hc
        simp at hc
      exact mem_union_left _ (mem_union_left _ (no_base_head h hu I hh))
    · exact mem_union_left _ (mem_union_right _ (hf ▸ I.full))
    exact mem_union_right _ (hg ▸ I.full)
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  rw [A.first.count A.single A.left, A.second.count A.single A.right, A.mid.count A.single A.long]

theorem ShortDuo.spoke_named (D : C.ShortDuo S e f g r s)
    (H : C.BaseKey g r) (he : C.fullTriangles e = C.basicTriangles e)
    (B : C.BasicSpoke e T) : ∃ U, C.NamedHeads S U ∧ U.card ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := D.spoke_unchanged h H B
  refine ⟨C.basicTriangles e ∪ C.basicTriangles f ∪ C.baseTriangles g, ?_, ?_⟩
  · intro K σ c W p k I hn
    have hp := I.2.2.1
    rw [D.different_face h, mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact mem_union_left _ (mem_union_left _ (he ▸ I.full))
    · rcases (I.at_outer h.feasible hn).1 with H|H
      · exact mem_union_left _ (mem_union_right _ (I.basic H))
      exact False.elim (notMem_empty _ (h₁ ▸ (mem_exteriorBases.mp (I.option H)).1))
    rcases (I.at_outer h.feasible hn).1 with H|H
    · exact False.elim (D.no_third H)
    exact mem_union_right _ (mem_exteriorBases.mp (I.option H)).1
  have hc : (C.baseKeys g).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb =>
      (h₂ _ (C.mem_baseKeys.mp ha)).trans (h₂ _ (C.mem_baseKeys.mp hb)).symm
  rw [C.card_baseKeys h D.single D.third] at hc
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) hc).trans ?_)
  rw [D.count_first, D.swap.count_first]

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)} {p : ℝ} {d : ℕ}

omit h in
theorem CanPay.named_local {X : C.RegularIndex} (H : X.CanPay {i} p)
    (A : ∃ U, C.NamedHeads (X.entry i) U ∧ U.card ≤ d) :
    X.LocalPay {i} p (d * 3) 1 := by
  obtain ⟨U, hu, hc⟩ := A
  obtain ⟨B, hB, hb, hp⟩ := H.localize U (by simpa using hu) (Nat.mul_le_mul_right 3 hc)
  exact ⟨B, _, hb, Cut.Counts.of_purchase hB, hp⟩

theorem class_I_local (A : C.TripleOne (X.entry i) e f g r t)
    (hf : C.fullTriangles f = C.basicTriangles f) (hg : C.fullTriangles g = C.basicTriangles g)
    (ht : T ∈ C.basicTriangles f) (hn : ¬ SinglePartner F (X.entry i) T) :
    X.LocalPay {i} 86 9 1 :=
  (X.class_I h A hf hg ht hn).named_local (A.named h hf hg ht hn)

theorem duo_spoke_local (D : C.ShortDuo (X.entry i) e f g r s)
    (H : C.BaseKey g r) (he : C.fullTriangles e = C.basicTriangles e)
    (B : C.BasicSpoke e T) : X.LocalPay {i} (167 / 2) 9 1 :=
  (X.duo_spoke h D H he B).named_local (D.spoke_named h H he B)

end RegularIndex
end
end Tuza.ColorPlan
