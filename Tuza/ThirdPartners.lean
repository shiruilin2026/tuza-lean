import Tuza.ThirdOptions

/-! # The long and short partners in the two third-demand cases (§17) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r)
include A h

theorem two_long (H : C.SideBase S f m a d s) (ho : s ∉ extended G F) (hn : s ≠ r) :
    C.BasicKey f r ∧ C.BasicKey f s ∧ (C.basicTriangles f).card = 2 := by
  obtain ⟨hr,hs,hk⟩ := A.different h (.inr (H.exterior ho).2) hn
  exact ⟨hr,hs,by rw [← C.card_basicKeys A.single A.first,hk,card_pair hn.symm]⟩

theorem different_partners (H : C.SideBase S f m a d s) (ho : s ∉ extended G F) (hn : s ≠ r)
    (he : e = f ∨ e = g) (ht : {e,b,r} ∈ triangles G)
    (hb : b ∈ occupied (F \ C.B) \ bases (F \ C.B)) :
    SinglePartner F S {e,b,r} := by
  have hed : e ∈ S ∧ e ≠ m := by
    rcases he with rfl|rfl
    · exact ⟨A.first,A.fm⟩
    · exact ⟨A.second,A.gm⟩
  obtain ⟨P,hP,hne,hbp⟩ := C.base_loose_single h A.single A.last hed.1 hed.2.symm
    (H.exterior ho).2 hb (.inl ⟨A.basic.1,rfl⟩ : C.Tag r r) ht hn.symm
  exact ⟨P,hP,hne,not_disjoint_iff.mpr ⟨_,by simp,hbp⟩⟩

theorem long_partner (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t)
    (ht : {f,p,s} ∈ triangles G) (hp : p ∈ occupied (F \ C.B) \ bases (F \ C.B)) :
    SinglePartner F S {f,p,s} := by
  obtain ⟨k,hk⟩ := C.tag_of_red J.red
  have hn := (A.short_distinct h H ho J hk).2
  obtain ⟨P,hP,hne,hbp⟩ := C.base_loose_single h A.single A.second A.first A.fg.symm
    (show C.BaseKey g k from ⟨b,l,t,J.call,hk,J.red,J.triangle⟩)
    hp (.inl ⟨ho,rfl⟩ : C.Tag s s) ht hn.symm
  exact ⟨P,hP,hne,not_disjoint_iff.mpr ⟨_,by simp,hbp⟩⟩

include hinj

theorem short_pair (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t) : C.Paired d l := by
  obtain ⟨_,hk⟩ := C.tag_of_red J.red
  exact A.paired_extra h hinj H ho (.inr rfl) ⟨J.edge,A.gm,J.triangle,J.call,J.red⟩ hk

theorem one_short (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t) :
    C.fullTriangles g \ C.basicTriangles g = {{g,b,t}} := by
  ext T
  rw [mem_singleton]
  constructor
  · intro ht
    obtain ⟨b',l',t',J',P',rfl⟩ := A.extra h hinj H ho (.inr rfl)
      (fun he => (A.fg he.symm).elim) ht
    obtain rfl := (A.short_pair h hinj H ho J).unique h.feasible P'
    obtain rfl := J.call.same_input J'.call h.feasible hinj
    obtain ⟨_,hk⟩ := C.tag_of_red J.red
    obtain ⟨_,hk'⟩ := C.tag_of_red J'.red
    obtain rfl := (common_partner_unique h A.single J.edge J'.edge J.triangle J'.triangle hk hk').2
    rfl
  · rintro rfl
    refine mem_sdiff.mpr ⟨C.mem_fullTriangles.mpr
      ⟨J.triangle,b,J.call.blue h.feasible,t,J.red,rfl⟩,?_⟩
    intro ht
    obtain ⟨ht,p,hp,q,hq,he⟩ := C.mem_basicTriangles.mp ht
    have htq := (C.basic_triangle_iff A.single A.second ht J.triangle he rfl J.contact.occupied hq).mpr rfl
    obtain rfl := htq
    obtain rfl := partner_of_same_red (show {g,p,q} ∈ triangles G by rwa [← he]) J.triangle
    obtain ⟨i,hi,hb,_⟩ := J.call
    exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨_,C.ordinary hi,hb⟩)

theorem no_long_base (H : C.SideBase S f m a d s) (ho : s ∉ extended G F)
    (J : C.SideBase S f g b l t) : C.baseTriangles f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨ht,p,q,k,hp,hk,rfl⟩ := C.mem_baseTriangles.mp ht
  obtain ⟨_,hu⟩ := C.tag_of_red hk
  have P := A.paired_extra h hinj H ho (.inl rfl) ⟨A.first,A.fm,ht,hp,hk⟩ hu
  obtain rfl := (A.short_pair h hinj H ho J).unique h.feasible P
  obtain rfl := J.call.same_input hp h.feasible hinj
  obtain ⟨_,hv⟩ := C.tag_of_red J.red
  exact A.fg (common_partner_unique h A.single A.first J.edge ht J.triangle hu hv).1

theorem shared_single (H : C.SideBase S f m a d r) (J : C.SideBase S f g b l t)
    (ht : T ∈ C.fullTriangles f) : SinglePartner F S T := by
  obtain ⟨ht,p,hp,k,hk,rfl⟩ := C.mem_fullTriangles.mp ht
  obtain ⟨q,hq⟩ := C.tag_of_red hk
  have nh : p ∉ bases (F \ C.B) := by
    intro hb
    obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hb
    have hrel := C.released_base hi hp hbi
    obtain ⟨l,hl,_⟩ := C.input _ hrel
    have hb' := C.mem_baseTriangles.mpr
      ⟨ht,p,l,k,⟨i,hrel,hbi,hl⟩,hk,rfl⟩
    rw [A.no_long_base h hinj H A.basic.1 J] at hb'
    exact notMem_empty _ hb'
  have hlo := mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,nh⟩
  have H' := (H.exterior A.basic.1).2
  have hn : q ≠ r := by
    rintro rfl
    exact A.missed h (.inr H') (.inl ⟨p,hlo,k,hq,ht⟩)
  obtain ⟨P,hP,hne,hbp⟩ := C.base_loose_single h A.single A.last A.first A.fm.symm H' hlo hq ht hn
  exact ⟨P,hP,hne,not_disjoint_iff.mpr ⟨_,by simp,hbp⟩⟩

omit A in
theorem shared_shape (A : C.ThirdGrowth (tri u v x) s(u,v) s(v,x) s(u,x) r)
    (H : C.SideBase (tri u v x) s(u,v) s(u,x) a d r)
    (J : C.SideBase (tri u v x) s(u,v) s(v,x) b l s(v,w))
    (W : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup) :
    ∃ z, r = s(x,z) ∧ a = s(u,z) ∧ b = s(x,w) ∧ C.SharedR u v x w y z d l := by
  obtain ⟨c,hc,he,hall⟩ := C.exterior_vertex h.feasible W.left A.last
    (.inr (H.exterior A.basic.1).2) A.basic.1
  have he' := hall _ A.second A.basic.any
  have hcx : c = x := by
    rw [Sym2.mem_iff] at he he'
    simp at hn
    grind only
  subst c
  obtain ⟨z,rfl⟩ := mk_from_mem hc
  have huz : u ≠ z := by
    rintro rfl
    exact A.basic.1 (mem_union_left _ (IsFeasible.single_sub A.single
      (by rw [eq_swap]; exact A.last)))
  obtain rfl := H.tip_form huz
  obtain rfl := (J.join_red hn).2
  have hz := H.common_tip h W.left W.right rfl rfl rfl
  refine ⟨z,rfl,rfl,rfl,W,?_,H,J,A.basic.1,A.short_pair h hinj H A.basic.1 J,A.clear h⟩
  simp at hn hz ⊢
  grind only

end ThirdGrowth
end Tuza.ColorPlan
