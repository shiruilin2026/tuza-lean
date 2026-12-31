import Tuza.LateShared

/-! # Marks on the third demand with a common old tip (§21)

Any transversal isolates two differently tagged bases and one
of them is on the third demand. The two new classes then suffice
for every incidence outside the old color. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace ShortDuo
variable (D : C.ShortDuo S e f g r r)
include D h

theorem face : S = {e, f, g} := by
  have hc := triangles_triple G _ ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  exact (eq_of_subset_of_card_le
    (insert_subset D.left (insert_subset D.right (singleton_subset_iff.mpr D.third)))
    (by simp [card_insert_of_notMem, D.ef, D.eg, D.fg, hc])).symm

theorem plain_third (P : C.PlainKey g k) (A : C.AnyKey e a) (hn : k ≠ a) : a = r := by
  have hk : k ≠ r := fun he => D.gap_excludes h (he ▸ P.any)
  by_contra ha
  exact C.no_list_triple h D.single D.third D.right D.left D.fg.symm D.eg.symm D.ef.symm
    P D.second.basic.plain A hk hn (Ne.symm ha)

theorem plain_left (P : C.PlainKey e a) (A : C.AnyKey g k) (hn : k ≠ a) : a = r := by
  have hk : k ≠ r := fun he => D.gap_excludes h (he ▸ A)
  by_contra ha
  exact C.no_list_triple h D.single D.left D.right D.third D.ef D.eg D.fg
    P D.second.basic.plain A ha hn.symm hk.symm

theorem bases_of_transversal {P : S → Finset (Sym2 V)} {κ : S → Sym2 V}
    (hp : C.Transversal S P κ) :
    ∃ k l, C.BaseKey g k ∧ (C.BaseKey e l ∨ C.BaseKey f l) ∧ k ≠ l := by
  let i : S := ⟨e, D.left⟩
  let j : S := ⟨f, D.right⟩
  let m : S := ⟨g, D.third⟩
  have A : C.Incidence S (P i) e (κ i) := hp.2 i
  have B : C.Incidence S (P j) f (κ j) := hp.2 j
  have H : C.Incidence S (P m) g (κ m) := hp.2 m
  have hij : κ i ≠ κ j := fun he => D.ef (congrArg Subtype.val (hp.1 he))
  have him : κ i ≠ κ m := fun he => D.eg (congrArg Subtype.val (hp.1 he))
  have hjm : κ j ≠ κ m := fun he => D.fg (congrArg Subtype.val (hp.1 he))
  have hk : C.BaseKey g (κ m) := by
    apply (C.incidence_key H).resolve_left
    intro pl
    exact hij ((D.plain_third h pl A.any him.symm).trans
      (D.swap.plain_third h pl B.any hjm.symm).symm)
  rcases C.incidence_key A with ha|ha
  · rcases C.incidence_key B with hb|hb
    · exact False.elim (hij ((D.plain_left h ha H.any him.symm).trans
        (D.swap.plain_left h hb H.any hjm.symm).symm))
    exact ⟨_, _, hk, .inr hb, hjm.symm⟩
  exact ⟨_, _, hk, .inl ha, him.symm⟩

variable (H : C.BaseKey g k) (A : C.BaseKey e l) (hn : k ≠ l)
include hinj H A hn

theorem right_key (I : C.Incidence S T f a) : a = r ∨ a = k := by
  by_cases he : a = k
  · exact .inr he
  rcases C.incidence_key I with hp|hb
  · exact .inl (D.swap.plain_left h hp (.inr H) (Ne.symm he))
  exact False.elim (hn (three_base_keys h hinj D.single D.third D.left D.right
    D.eg.symm D.fg.symm D.ef H A hb).1)

theorem third_class (I : C.Incidence S T g a) : a = k ∨ a = l := by
  by_cases he : a = l
  · exact .inr he
  rcases C.incidence_key I with hp|hb
  · exact False.elim ((D.different h A) (D.plain_third h hp (.inr A) he).symm)
  by_contra! hh
  exact (C.base_pair_limit h hinj D.single D.left D.third D.eg A H hb hh.1.symm).elim
    hn.symm (Ne.symm he)

theorem left_key (I : C.Incidence S T e a) : a = r ∨ a = k ∨ a = l := by
  by_cases he : a = k
  · exact .inr (.inl he)
  rcases C.incidence_key I with hp|hb
  · exact .inl (D.plain_left h hp (.inr H) (Ne.symm he))
  by_cases hl : a = l
  · exact .inr (.inr hl)
  exact False.elim ((C.base_pair_limit h hinj D.single D.third D.left D.eg.symm
    H A hb (Ne.symm hl)).elim hn (Ne.symm he))

theorem all_keys (I : C.Incidence S T p a) : a = r ∨ a = k ∨ a = l := by
  have hp := I.2.2.1
  rw [D.face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact D.left_key h hinj H A hn I
  · exact (D.right_key h hinj H A hn I).imp_right Or.inl
  exact .inr (D.third_class h hinj H A hn I)

theorem no_right_extra (L : C.AnyKey g l) : ¬ C.Incidence S T f k := by
  intro I
  rcases C.incidence_key I with hp|hb
  · exact D.old_ne h H (D.swap.plain_left h hp L hn.symm)
  exact hn (three_base_keys h hinj D.single D.third D.left D.right D.eg.symm D.fg.symm
    D.ef H A hb).1

end ShortDuo
end Tuza.ColorPlan
