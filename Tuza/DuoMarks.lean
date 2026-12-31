import Tuza.DuoProbe

/-! # A light ticket with no additional exterior key on the third list (§21) -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}


theorem Incidence.at_given (I : C.Incidence S T e k) (hk : k ∉ extended G F)
    (ht : {e,p,k} ∈ triangles G) : T = {e,p,k} := by
  obtain ⟨hu,_,_,_,f,_,r,_,hr,rfl⟩ := I
  obtain rfl := C.exterior_tag hr hk
  obtain rfl := partner_of_same_red hu ht
  rfl

namespace ShortDuo
variable (D : C.ShortDuo S e f g r r) (K : C.BlockKit)
include D h hi

theorem one_mark (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (A : C.ExteriorOption e a) : K.DuoOutcome S := by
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
  refine .stop (BlockKit.DuoPlan.scaled h.feasible D.single (D.mark_local h hi hg ho K A)
    (by decide) L ?_ (by norm_num))
  rintro T _ _ I ⟨rfl,rfl⟩
  exact mem_singleton.mpr (I.at_given A.1 ht)

theorem duo_marks (hg : (C.fullTriangles g).Nonempty)
    (ho : ∀ t, ¬ C.ExteriorOption g t) (hn : ¬ C.IndependentList S) :
    K.DuoOutcome S := by
  by_cases he : ∃ a, C.ExteriorOption e a
  · obtain ⟨a,A⟩ := he
    exact D.one_mark h hi K hg ho A
  by_cases hf : ∃ a, C.ExteriorOption f a
  · obtain ⟨a,A⟩ := hf
    exact D.swap.one_mark h hi K hg ho A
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
