import Tuza.LateMarks

/-! # One of the two new mark classes occurs at most twice (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k r s t a b p q d l j m : Sym2 V}
    {u v w x y z α : V} (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


noncomputable section

open Classical in
def atColor (C : ColorPlan G F) (S : Finset (Sym2 V)) (e k : Sym2 V) :=
  univ.filter (fun T => C.Incidence S T e k)

open Classical in
def colorLoad (C : ColorPlan G F) (S : Finset (Sym2 V)) (k : Sym2 V) :=
  univ.filter (fun z : Sym2 V × Finset (Sym2 V) => C.Incidence S z.2 z.1 k)

@[simp] theorem mem_atColor : T ∈ C.atColor S e k ↔ C.Incidence S T e k := by simp [atColor]

@[simp] theorem mem_colorLoad : (e, T) ∈ C.colorLoad S k ↔ C.Incidence S T e k :=
  by simp [colorLoad]

include h in
theorem atColor_bound (hs : {S} ∈ F) (he : e ∈ S) (hp : ¬ C.PlainKey e k) :
    (C.atColor S e k).card ≤ 1 := by
  have aux {T} (I : C.Incidence S T e k) :
      ∃ a d r, C.Calls a d ∧ C.Tag r k ∧ C.Red r ∧ T = {e, a, r} := by
    obtain ⟨ht, _, _, _, a, ha, r, hr, hk, rfl⟩ := I
    by_cases hb : a ∈ bases (F \ C.B)
    · obtain ⟨i, hi, hf⟩ := mem_biUnion.mp hb
      have hl := C.released_base hi ha hf
      obtain ⟨_, hd, _⟩ := C.input _ hl
      exact ⟨_, _, _, ⟨_, hl, hf, hd⟩, hk, hr, rfl⟩
    exact False.elim (hp ⟨_, mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, hb⟩, _, hk, hr, ht⟩)
  apply card_le_one.mpr
  intro T ht U hu
  rw [mem_atColor] at ht hu
  obtain ⟨_, _, _, ha, hk, hr, rfl⟩ := aux ht
  obtain ⟨_, _, _, hb, hl, hs', rfl⟩ := aux hu
  by_contra hne
  exact C.same_edge_class h hs he ht.1 hu.1 hne rfl rfl ha hb hr hs' hk hl rfl

theorem load_two (he : (C.atColor S e k).card ≤ 1) (hf : (C.atColor S f k).card ≤ 1)
    (hall : ∀ p T, C.Incidence S T p k → p = e ∨ p = f) :
    (C.colorLoad S k).card ≤ 2 := by
  have hs : C.colorLoad S k ⊆ (C.atColor S e k).image (Prod.mk e) ∪
      (C.atColor S f k).image (Prod.mk f) := by
    rintro ⟨p, T⟩ hp
    rw [mem_colorLoad] at hp
    rcases hall p T hp with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨_, mem_atColor.mpr hp, rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_, mem_atColor.mpr hp, rfl⟩)
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_image_le.trans he) (card_image_le.trans hf))

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r)
include h hinj D

theorem small (H : C.BaseKey g k) (A : C.BaseKey e l) (hn : k ≠ l) :
    (C.colorLoad S k).card ≤ 2 ∨ (C.colorLoad S l).card ≤ 2 := by
  have hkr := D.old_ne h H
  have hrl := D.different h A
  have hg := atColor_bound h D.single D.third
    (show ¬ C.PlainKey g k from fun P => hrl (D.plain_third h P (.inr A) hn).symm)
  by_cases hl : C.AnyKey g l
  · have he := atColor_bound h D.single D.left
      (show ¬ C.PlainKey e k from fun P => hkr (D.plain_left h P hl hn.symm))
    left
    apply load_two he hg
    intro p T I
    have hp := I.2.2.1
    rw [D.face h, mem_insert, mem_insert, mem_singleton] at hp
    rcases hp with h'|h'|h'
    · exact .inl h'
    · subst p
      exact False.elim (D.no_right_extra h hinj H A hn hl I)
    exact .inr h'
  have he := atColor_bound h D.single D.left
    (show ¬ C.PlainKey e l from fun P => hrl (D.plain_left h P (.inr H) hn).symm)
  right
  apply load_two he he
  intro p T I
  have hp := I.2.2.1
  rw [D.face h, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp with h'|h'|h'
  · exact .inl h'
  · subst p
    exact False.elim ((D.right_key h hinj H A hn I).elim hrl.symm hn.symm)
  subst p
  exact False.elim (hl I.any)

theorem small_color {P : S → Finset (Sym2 V)} {κ : S → Sym2 V}
    (hp : C.Transversal S P κ) :
    ∃ k l, k ≠ r ∧ l ≠ r ∧ k ≠ l ∧ (C.colorLoad S k).card ≤ 2 ∧
      ∀ T p a, C.Incidence S T p a → a = r ∨ a = k ∨ a = l := by
  have aux {e f k l} (B : C.ShortDuo S e f g r r) (H : C.BaseKey g k)
      (A : C.BaseKey e l) (hn : k ≠ l) :
      ∃ i j, i ≠ r ∧ j ≠ r ∧ i ≠ j ∧ (C.colorLoad S i).card ≤ 2 ∧
        ∀ T p a, C.Incidence S T p a → a = r ∨ a = i ∨ a = j := by
    have hk := B.old_ne h H
    have hl := (B.different h A).symm
    rcases B.small h hinj H A hn with hh|hh
    · exact ⟨k, l, hk, hl, hn, hh, fun _ _ _ => B.all_keys h hinj H A hn⟩
    exact ⟨l, k, hl, hk, hn.symm, hh, fun _ _ _ I =>
      (B.all_keys h hinj H A hn I).imp_right Or.symm⟩
  obtain ⟨k, l, H, A, hn⟩ := D.bases_of_transversal h hp
  exact A.elim (fun A => aux D H A hn) (fun A => aux D.swap H A hn)

end ShortDuo
end
end Tuza.ColorPlan
