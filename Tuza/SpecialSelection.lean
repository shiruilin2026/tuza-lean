import Tuza.SpecialLengths

/-! # Choosing the special bases of Section 7

A selection is indexed by the singles, not by the books. All closed
strong singles have to be included. The admissible fan singles can be
included independently. In particular, taking all of them is possible.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {X : Finset (Finset (Sym2 V))} {S T : Finset (Sym2 V)}
    {P : PageGroup (Sym2 V)} {e : Sym2 V}

/-- The short edge ab must close the chosen book. Either of the two paired
partners may supply the required single. Uniqueness ranges over all fans. -/
structure ClosedFan (C : ColorPlan G F) (a b x u : V) : Prop where
  lengths : C.FanLengths a b x u
  partner : ∃ U : Finset (Sym2 V), {U} ∈ F ∧ (s(b,u) ∈ U ∨ s(x,u) ∈ U)
  unique : ∀ ⦃c d y v⦄, {tri c d y} ∈ F → C.FanLengths c d y v →
    s(a,u) = s(c,v) → tri a b x = tri c d y

def ClosedAt (C : ColorPlan G F) (S : Finset (Sym2 V)) (P : PageGroup (Sym2 V)) : Prop :=
  P ∈ books (F \ C.B) ∧ {S} ∈ F ∧
  ∃ a b x, S = tri a b x ∧ s(a,b) ∈ closings G P ∧ C.StrongLengths a b x

def MayChoose (C : ColorPlan G F) (S : Finset (Sym2 V)) (P : PageGroup (Sym2 V)) : Prop :=
  C.ClosedAt S P ∨ (P ∈ books (F \ C.B) ∧ {S} ∈ F ∧
    ∃ a b x u, S = tri a b x ∧ s(a,b) ∈ closings G P ∧ C.ClosedFan a b x u)

noncomputable def closedStrong (C : ColorPlan G F) : Finset (Finset (Sym2 V)) := by
  classical
  exact univ.filter fun S => ∃ P, C.ClosedAt S P

noncomputable def specialSingles (C : ColorPlan G F) : Finset (Finset (Sym2 V)) := by
  classical
  exact univ.filter fun S => ∃ P, C.MayChoose S P

@[simp] theorem mem_closedStrong : S ∈ C.closedStrong ↔ ∃ P, C.ClosedAt S P := by
  simp [closedStrong]

@[simp] theorem mem_specialSingles : S ∈ C.specialSingles ↔ ∃ P, C.MayChoose S P := by
  simp [specialSingles]

theorem closedStrong_subset (C : ColorPlan G F) : C.closedStrong ⊆ C.specialSingles := by
  intro S hs
  obtain ⟨P,hP⟩ := mem_closedStrong.mp hs
  exact mem_specialSingles.mpr ⟨P,.inl hP⟩

theorem MayChoose.closing (A : C.MayChoose S P) :
    P ∈ books (F \ C.B) ∧ {S} ∈ F ∧ ∃ e ∈ S, e ∈ closings G P := by
  rcases A with ⟨hp,hs,a,b,x,rfl,he,_⟩|⟨hp,hs,a,b,x,_,rfl,he,_⟩ <;>
    exact ⟨hp,hs,s(a,b),by simp [tri],he⟩

theorem MayChoose.site (A : C.MayChoose S P) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) :
    ∃ x y z, {tri x y z} ∈ F ∧ s(x,y) ∈ closings G P ∧ C.SpecialLists x y z := by
  rcases A with ⟨_,hs,a,b,x,rfl,he,L⟩|⟨_,hs,a,b,x,u,rfl,he,L⟩
  · exact ⟨b,a,x,by rw [tri_swap]; exact hs,by rw [eq_swap]; exact he,L.special h hinj hs⟩
  exact ⟨b,a,x,by rw [tri_swap]; exact hs,by rw [eq_swap]; exact he,L.lengths.special⟩

theorem MayChoose.owner (A : C.MayChoose S P) (h : IsFeasible (triangles G) F)
    (ht : {T} ∈ F) (he : e ∈ T) (hc : e ∈ closings G P) : S = T := by
  obtain ⟨hp,hs,f,hf,hf'⟩ := A.closing
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  have hn := (h.valid _ (mem_sdiff.mp hp).1).closings_card hb
  obtain rfl := card_le_one.mp hn _ hf' _ hc
  exact singleton_injective (h.owner hs ht (by simpa using hf : f ∈ support {S}) (by simpa using he))

structure SpecialSelection (C : ColorPlan G F) (X : Finset (Finset (Sym2 V))) where
  required : C.closedStrong ⊆ X
  book : X → PageGroup (Sym2 V)
  allowed : ∀ i, C.MayChoose i.val (book i)
  strong : ∀ i, i.val ∈ C.closedStrong → C.ClosedAt i.val (book i)

theorem exists_specialSelection (hX : C.closedStrong ⊆ X) (hY : X ⊆ C.specialSingles) :
    Nonempty (C.SpecialSelection X) := by
  classical
  have H (i : X) : ∃ P, C.MayChoose i.val P ∧ (i.val ∈ C.closedStrong → C.ClosedAt i.val P) := by
    by_cases hi : i.val ∈ C.closedStrong
    · obtain ⟨P,hp⟩ := mem_closedStrong.mp hi
      exact ⟨P,.inl hp,fun _ => hp⟩
    obtain ⟨P,hp⟩ := mem_specialSingles.mp (hY i.property)
    exact ⟨P,hp,fun h => (hi h).elim⟩
  choose book allowed strong using H
  exact ⟨hX,book,allowed,strong⟩

noncomputable def chooseAll (C : ColorPlan G F) : C.SpecialSelection C.specialSingles :=
  Classical.choice (exists_specialSelection C.closedStrong_subset (Subset.refl _))

namespace SpecialSelection
variable (M : C.SpecialSelection X)

def selected : GroupFamily (Sym2 V) := univ.image M.book

include M

theorem injective (h : IsFeasible (triangles G) F) : Function.Injective M.book := by
  intro i j hij
  obtain ⟨_,hs,e,he,hc⟩ := (M.allowed j).closing
  exact Subtype.ext ((M.allowed i).owner h hs he (hij.symm ▸ hc))

theorem count (h : IsFeasible (triangles G) F) : M.selected.card = X.card := by
  rw [selected,card_image_of_injective _ (M.injective h),card_univ,Fintype.card_coe]

theorem specialBooks (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) :
    C.SpecialBooks M.selected := by
  constructor
  · intro P hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (M.allowed i).closing.1
  · intro P hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (M.allowed i).site h hinj
  · intro S hs P hp Q hq e he hc f hf hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact congrArg M.book (Subtype.ext (((M.allowed i).owner h.feasible hs he hc).trans
      ((M.allowed j).owner h.feasible hs hf hd).symm))

end SpecialSelection

theorem SpecialBooks.card_bases (M : C.SpecialBooks D) (h : IsFeasible (triangles G) F) :
    (bases D).card = D.card := by
  have hB : books D = D := filter_eq_self.mpr fun P hp => (mem_filter.mp (M.ordinary hp)).2
  have hD : D ⊆ F := fun _ hp => (mem_sdiff.mp (mem_filter.mp (M.ordinary hp)).1).1
  have hc := (h.mono hD).card_core (triangles_triple G)
  rw [hB] at hc
  rw [bases,hB]
  omega

end Tuza.ColorPlan
