import Tuza.FanTurnShape

/-! # The data associated to a reconfigured base (§10.1) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

namespace ColorPlan
variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

structure FanMove (C : ColorPlan G F) (S : Finset (Sym2 V)) (P : PageGroup (Sym2 V))
    (e r : Sym2 V) : Prop extends C.Switch S P e r where
  position : ∃ x y a, S = tri x y a ∧ s(x,y) ∈ closings G P ∧ C.FanWitness S s(x,y) r
  companion : ∀ T ∈ triangles G, e ∈ T → r ∈ T → T ⊆ insert r (extended G F)
  separate : S ∉ C.specialSingles

include h hi

theorem SpokeFan.not_special (B : C.SpokeFan a x y u P Q) (L : C.FanLengths a x y u) :
    tri a x y ∉ C.specialSingles := by
  intro hs
  obtain ⟨I,hI⟩ := mem_specialSingles.mp hs
  rcases hI with hI|⟨_,_,b,c,d,t,heq,_,A⟩
  · exact L.not_closedStrong h hi (mem_closedStrong.mpr ⟨I,hI⟩)
  have R : C.FanWitness (tri a x y) s(x,y) s(a,u) :=
    ⟨B.single,_,_,_,_,rfl,rfl,rfl,L⟩
  have R' : C.FanWitness (tri a x y) s(c,d) s(b,t) :=
    ⟨B.single,_,_,_,_,heq,rfl,rfl,A.lengths⟩
  obtain ⟨hl,hr⟩ := R.unique h R'
  have ht := (h.feasible.valid _ B.single).subset (mem_singleton_self _)
  rw [tri_rotate] at ht
  rw [tri_rotate,tri_rotate b c d] at heq
  have hab : a = b := by
    apply tri_tip_inj ht
    rcases Sym2.eq_iff.mp hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact heq
    rw [tri_swap y x b] at heq
    exact heq
  have hut : u = t := by rw [Sym2.eq_iff] at hr; grind only
  obtain ⟨U,hU,hU'⟩ := A.partner
  have hcore (e) (he : e ∈ U) : e ∈ core (F \ C.B) :=
    mem_biUnion.mpr ⟨_,C.single_ordinary hU,by simpa using he⟩
  subst t
  rcases Sym2.eq_iff.mp hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hU' with hx|hy
  · exact B.offLeft (hcore _ hx)
  · exact B.offRight (hcore _ hy)
  · exact B.offRight (hcore _ hx)
  exact B.offLeft (hcore _ hy)

theorem SpokeFan.move (B : C.SpokeFan a x y u P P) (L : C.FanLengths a x y u) :
    ∃ v, C.FanMove (tri a x y) P s(u,v) s(a,u) := by
  obtain ⟨v,K⟩ := B.same_corners h
  have J := B.turn h K
  rw [← tri_rotate] at J
  refine ⟨v,J,⟨x,y,a,tri_rotate _ _ _,B.closure h.feasible B.right,?_⟩,
    fun _ ht he hr => B.turn_red L h K ht he hr,B.not_special h hi L⟩
  exact ⟨B.single,_,_,_,_,rfl,rfl,rfl,L⟩

namespace FanMove
variable (M : C.FanMove S P e r)
include M
omit hi in
theorem compulsory : e ∈ C.compulsory := by
  obtain ⟨x,y,a,he,hc,_⟩ := M.position
  have hn : P ∉ C.release := by
    intro hm
    obtain ⟨d,hd,ho⟩ := C.input _ hm
    obtain ⟨hp,hpc⟩ := mem_filter.mp M.book
    have hd' := card_le_one.mp ((h.feasible.valid _ (mem_sdiff.mp hp).1).closings_card hpc)
      _ hd _ hc
    exact ho (hd'.symm ▸ mem_biUnion.mpr ⟨_,C.single_ordinary M.single,by simp [he,tri]⟩)
  exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨M.book,hn⟩,M.turn.old⟩

omit hi in
theorem not_selected : P ∉ C.chooseAll.selected := by
  intro hp
  obtain ⟨x,y,a,he,hc,_⟩ := M.position
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  have eq := (C.chooseAll.allowed i).owner h.feasible M.single
    (by simp [he,tri] : s(x,y) ∈ _) hc
  exact M.separate (eq ▸ i.property)

omit hi in
theorem not_special_base : e ∉ bases C.chooseAll.selected := by
  intro he
  obtain ⟨I,hI,hei⟩ := mem_biUnion.mp he
  have him := (mem_filter.mp hI).1
  obtain ⟨i,_,rfl⟩ := mem_image.mp him
  have hb := (C.chooseAll.allowed i).closing.1
  have eq := h.feasible.owner (mem_sdiff.mp (mem_filter.mp M.book).1).1
    (mem_sdiff.mp (mem_filter.mp hb).1).1 (fixed_subset _ M.turn.old) (fixed_subset _ hei)
  apply M.not_selected h
  rw [eq]
  exact mem_image_of_mem _ (mem_univ i)

end FanMove
end ColorPlan
end Tuza
