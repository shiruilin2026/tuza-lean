import Tuza.DuoCommon

/-! # The terminal purchase for a third list with marks only -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r) (K : C.BlockKit)
include D h hi

theorem one_mark_stop (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (A : C.ExteriorOption e a) : K.DuoPlan S (fun _ _ => False) 0 := by
  obtain ⟨k,hk⟩ := base_triangles_nonempty (hg.mono (D.gap_has_base h A))
  have he : C.OnlySingles S e := by
    intro T ht
    obtain ⟨p,hp,rfl⟩ := D.first.only ht
    obtain ⟨U,hU,hn,hm⟩ := C.base_loose_single h D.single D.third D.left D.eg.symm hk hp
      (a := r) (.inl ⟨D.first.basic.1,rfl⟩) (C.mem_basicTriangles.mp ht).1 (D.old_ne h hk).symm
    exact ⟨_,hU,hn,not_disjoint_iff.mpr ⟨_,by simp,hm⟩⟩
  obtain ⟨p,d,hp,ht⟩ := A.triangle
  have L : C.Lights S {{e,p,a}} 1 := by
    refine ⟨?_,by simp⟩
    intro T hT
    obtain rfl := mem_singleton.mp hT
    exact ⟨_,D.left,mem_exteriorBases.mpr
        ⟨C.mem_baseTriangles.mpr ⟨ht,_,_,_,hp,.inl A.1,rfl⟩,_,by simp,A.1⟩,
      he.free h.feasible D.single D.left⟩
  refine BlockKit.DuoPlan.scaled h.feasible D.single (D.mark_local h hi hg ho K A)
    (by decide) L ?_ (by norm_num)
  rintro T _ _ I ⟨rfl,rfl⟩
  exact mem_singleton.mpr (I.at_given A.1 ht)

theorem duo_marks_stop (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (hn : ¬ C.IndependentList S) :
    K.DuoPlan S (fun _ _ => False) 0 := by
  by_cases he : ∃ a, C.ExteriorOption e a
  · obtain ⟨a,A⟩ := he
    exact D.one_mark_stop h hi K hg ho A
  by_cases hf : ∃ a, C.ExteriorOption f a
  · obtain ⟨a,A⟩ := hf
    exact D.swap.one_mark_stop h hi K hg ho A
  exfalso
  apply hn
  apply IndependentList.common D
  intro p hp a ha
  rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact he ⟨_,ha⟩
  · exact hf ⟨_,ha⟩
  exact ho a ha

end ShortDuo
end
end Tuza.ColorPlan

