import Tuza.DuoManyDisp
import Tuza.ShorterBound

/-! # Multiple dispensable contacts force a shared third red -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}



variable {u v : Sym2 V}

include h hi

theorem supply_shared (A : C.ThirdGrowth (X.entry i) e f g r)
    (H : C.ManyDisp (X.entry i)) :
    (∃ a d, C.SideBase (X.entry i) e g a d r) ∧
    (∃ b l t, C.SideBase (X.entry i) e f b l t) ∧
    ∀ U n k, C.Incidence (X.entry i) U n k → C.Dispensable (X.entry i) U → n = e := by
  obtain ⟨m,hm,T,ht,U,hu,htu,hd,hd'⟩ := H
  obtain ⟨p,B⟩ := A.basic.primary
  have hme : m = e := by
    rcases A.location h hm with hh|hh|hh
    · exact hh
    · subst m
      exact False.elim (htu ((A.short_basic B ht).trans (A.short_basic B hu).symm))
    subst m
    obtain ⟨hw,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
    exact False.elim (A.empty r ⟨hr,a,ha,hw⟩)
  subst m
  obtain ⟨k,I⟩ := X.duo_full_incidence h A.first (C.basic_sub_full e ht)
  obtain ⟨κ,_,hz⟩ := dispense_bases h hi A.single I hd
  obtain ⟨b,l,t,J,_⟩ := (hz ⟨f,A.second⟩ A.fg.symm).as_side A.second A.fg.symm
  obtain ⟨a,d,s,M,tag⟩ := (hz ⟨g,A.last⟩ A.fm.symm).as_side A.last A.fm.symm
  refine ⟨?_,⟨b,l,t,J⟩,fun U n k I' hd' => dispense_unique h hi A.single I hd I' hd'⟩
  have ho := A.outside h (k := κ ⟨g,A.last⟩) (.inr (hz ⟨g,A.last⟩ A.fm.symm))
  obtain he := C.exterior_tag tag ho
  have hs : s ∉ extended G F := by rwa [he]
  by_cases hh : s = r
  · exact ⟨a,d,hh ▸ M⟩
  obtain ⟨_,hs',hc⟩ := A.two_long h M hs hh
  have hedge : C.basicTriangles e = {T,U} :=
    (eq_of_subset_of_card_le (insert_subset ht (singleton_subset_iff.mpr hu))
      (by rw [card_pair htu,hc])).symm
  obtain ⟨q,Q⟩ := hs'.primary
  have hw := Q.basic
  rw [hedge,mem_insert,mem_singleton] at hw
  have hdisp : C.Dispensable (X.entry i) {e,q,s} := by
    rcases hw with hv|hv
    · rwa [hv]
    rwa [hv]
  obtain ⟨_,P,φ,D,j,hj⟩ := hdisp
  have hm' := (D.2 j).demand_mem
  rw [hj,mem_insert,mem_insert,mem_singleton] at hm'
  have hj' : j.val = e := hm'.resolve_right (by
    rintro (hh|hh)
    · exact C.tagged_partner_out h.feasible A.single A.first Q.triangle (.inl ⟨hs,rfl⟩ : C.Tag s s)
        (hh ▸ j.property)
    exact hs (mem_union_left _ (IsFeasible.single_sub A.single (hh ▸ j.property))))
  have hφ := C.tag_exterior hs ((D.2 j).key_of_red h.feasible
    (show s ∈ P j by rw [hj];simp) (.inl hs))
  have hφ' := A.same_key h (D.2 ⟨g,A.last⟩).any (.inr (M.exterior hs).2)
  have hjg : j.val = g := congrArg Subtype.val (D.1 (hφ.symm.trans hφ'.symm))
  exact False.elim (A.fm (hj'.symm.trans hjg))

end
end Tuza.ColorPlan.RegularIndex
