import Tuza.GiantData

/-! # Basic contacts on the priority demand of U' (§9.1)

If the book of the basic contact meets the single in another vertex,
it supplies a second spoke there. We use this both to force a single
partner on the long demand and to locate the book relative to S.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Finset (Sym2 V)}
    {f g m w r e a t : Sym2 V} {P : PageGroup (Sym2 V)} {x y u z : V}

/-- A second vertex z shared with the single supplies a new ordinary
spoke, with the same exterior red edge. -/
theorem across_basic (h : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (hP : P ∈ books (F \ C.B)) (hxy : s(x,y) ∈ S)
    (hxu : s(x,u) ∈ support P) (hyu : s(y,u) ∈ G.edgeSet)
    (hr : s(y,u) ∉ extended G F)
    (hz : OnGroup {S} z) (hp : OnGroup P z) (hxz : x ≠ z) :
    y ≠ z ∧ s(y,z) ∈ S ∧ C.OrdinarySpoke s(z,u) ∧
      {s(y,z),s(z,u),s(y,u)} ∈ triangles G := by
  obtain ⟨e,he,hze⟩ := hz
  rw [support_singleton] at he
  have hS := (h.valid _ hs).subset (mem_singleton_self S)
  have hxz' := triangle_ends hS hxy he (by simp : x ∈ s(x,y)) hze hxz
  have hf := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  obtain ⟨hzu,hn⟩ := hf.across_single (C.single_ordinary hs) hxz' hP hxu hp
  have hPo := (mem_filter.mp hP).1
  have hyz : y ≠ z := fun hh => hr (mem_union_left _
    (support_subset_occupied (mem_sdiff.mp hPo).1 (hh.symm ▸ hzu)))
  have hyz' := triangle_ends hS hxy he (by simp : y ∈ s(x,y)) hze hyz
  refine ⟨hyz,hyz',⟨_,hP,hzu,?_⟩,?_⟩
  · intro hm
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hm
    obtain rfl := hf.owner hi hPo (fixed_subset _ hei) hzu
    exact hn hei
  · rw [← tri_edges]
    exact triangle_mem G (triangle_subset_edges G hS hyz') (hf.support_edge hPo hzu)
      (show G.Adj y u from hyu).symm

namespace Giant
variable (A : C.Giant S f g m w r P) (h : IsOptimal (triangles G) F)
include A h

/-- Different exterior red edges force the two spokes to lie in one book. -/
theorem common_book (ht : {f,a,t} ∈ triangles G) (ha : C.OrdinarySpoke a)
    (hout : t ∉ extended G F) (hne : r ≠ t) : a ∈ support P := by
  have fg := (A.distinct h.feasible).1
  obtain ⟨H,ho,hsub,hr,ht',hdis,_⟩ := C.expose_opposite h A.single A.second A.first
    fg.symm A.triangle ht A.ordinary.nonbase ha.nonbase A.tag (l := t) (.inl ⟨hout,rfl⟩) hne
  exact ho.same_spoke_book (triangles_triple G) (hsub (C.single_ordinary A.single))
    A.second A.first A.triangle ht hdis hr ht' (A.ordinary.off_core ho.feasible hsub)
    (ha.off_core ho.feasible hsub) (hsub (mem_filter.mp A.book).1) A.spoke

/-- For a distinct red edge the spoke must pass through the common
vertex of the two demands. In particular its red edge misses g. -/
theorem red_misses (ht : {f,a,t} ∈ triangles G) (ha : C.OrdinarySpoke a)
    (hout : t ∉ extended G F) (hne : r ≠ t) : Apart t g := by
  have haP := A.common_book h ht ha hout hne
  obtain ⟨b,c,v,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  intro p hp hpg
  have hvc : v ∉ g := fun hm => C.tip_outside h.feasible A.single A.first ht
    (k := s(c,v)) (.inl ⟨hout,rfl⟩) (by simp : v ∈ s(b,v)) (by simp)
    ⟨_,by simpa using A.second,hm⟩
  obtain rfl := (Sym2.mem_iff.mp hp).resolve_right fun hh => hvc (hh ▸ hpg)
  obtain ⟨z,hzg,hzw⟩ := common_vertex_in_triangle A.triangle
    (by simp : g ∈ _) (by simp : w ∈ _)
  have hbz : b ≠ z := by
    rintro rfl
    have hbp := (show G.Adj b p from triangle_subset_edges G ht (by simp : s(b,p) ∈ _)).ne
    exact (A.distinct h.feasible).1 (Sym2.eq_of_ne_mem hbp (by simp) (by simp) hzg hpg)
  obtain ⟨hpz,_,hsp,hu⟩ := across_basic h.feasible A.single A.book A.first haP
    (triangle_subset_edges G ht (by simp)) hout ⟨_,by simpa using A.second,hzg⟩
    ⟨_,A.spoke,hzw⟩ hbz
  have hg : g = s(p,z) := Sym2.eq_of_ne_mem hpz hpg hzg (by simp) (by simp)
  rw [← hg] at hu
  exact hne (A.unique _ ⟨hout,_,hsp.nonbase,hu⟩).symm

/-- Lemma 9.1 in its obstruction form. -/
theorem no_spoke (ha : C.OrdinarySpoke a) (hout : t ∉ extended G F)
    (ht : {f,a,t} ∈ triangles G) : False := by
  obtain ⟨hfg,hfm,hgm⟩ := A.distinct h.feasible
  have hb : C.BasicKey f t := ⟨hout,a,ha.nonbase,ht⟩
  have share {e k} (he : e ∈ S) (hne : f ≠ e) (hk : C.BaseKey e k) : k = t := by
    obtain ⟨b,d,z,hc,hz,hr,hu⟩ := hk
    exact C.base_spoke_class h A.single he A.first hne.symm hu ht rfl rfl hc hr hz
      (.inl ⟨hout,rfl⟩) (mem_sdiff.mp ha.nonbase).1 (by obtain ⟨_,_,_,hn⟩ := ha; exact hn)
  rcases A.added with ⟨k,hk⟩|hk
  · have he := share A.second hfg hk
    subst k
    have hn : r ≠ t := fun hh => C.basic_not_base h A.single A.second (hh ▸ A.basic) hk
    obtain ⟨p,hp,_,hall⟩ := C.exterior_vertex h.feasible A.single A.first hb.any hout
    exact A.red_misses h ht ha hout hn p hp (hall _ A.second (.inr hk))
  have he := share A.last hfm hk
  exact C.exterior_pair h A.single A.first A.second A.last hfg hfm hgm
    (he.symm ▸ hb.any) A.basic.any (.inr hk) A.outer

/-- Every basic contact on the long demand has a single partner. -/
theorem giant (ha : a ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hout : t ∉ extended G F) (ht : {f,a,t} ∈ triangles G) :
    ∃ Q, {Q} ∈ F ∧ Q ≠ S ∧ a ∈ Q := by
  obtain ⟨ho,hnb⟩ := mem_sdiff.mp ha
  obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ho
  have hiF := (mem_sdiff.mp hi).1
  rcases h.feasible.valid _ hiF with ⟨Q,_,rfl⟩|⟨Q,_,T,_,hn,_,rfl⟩
  · rw [support_singleton] at hai
    exact ⟨Q,hiF,fun he => C.tagged_partner_out h.feasible A.single A.first ht
      (a := t) (.inl ⟨hout,rfl⟩) (he ▸ hai),hai⟩
  have hiB : ({Q,T} : PageGroup _) ∈ books (F \ C.B) := mem_filter.mpr ⟨hi,card_pair hn⟩
  refine False.elim (A.no_spoke h ⟨_,hiB,hai,?_⟩ hout ht)
  intro hm
  obtain ⟨j,hj,haj⟩ := mem_biUnion.mp hm
  obtain rfl := h.feasible.owner (mem_sdiff.mp hj).1 hiF (fixed_subset _ haj) hai
  exact hnb (mem_biUnion.mpr ⟨_,hiB,haj⟩)

theorem giant_key (ht : C.BasicKey f t) :
    ∃ Q, {Q} ∈ F ∧ Q ≠ S ∧ ∃ a ∈ Q, {f,a,t} ∈ triangles G := by
  obtain ⟨hout,a,ha,ht⟩ := ht
  obtain ⟨Q,hQ,hne,haQ⟩ := A.giant h ha hout ht
  exact ⟨_,hQ,hne,a,haQ,ht⟩

/-- The spoke book meets the single only through the end of w on g. -/
theorem book_meets (hp : OnGroup P z) (hs : OnGroup {S} z) : z ∈ g ∧ z ∈ w := by
  have ht := A.triangle
  obtain ⟨x,y,u,rfl,rfl,rfl,_⟩ := named_contact ht rfl
  by_cases hx : x = z
  · simp [← hx]
  obtain ⟨_,he,hsp,hu⟩ := across_basic h.feasible A.single A.book A.second A.spoke
    (triangle_subset_edges G ht (by simp)) A.outer hs hp hx
  rw [A.face,mem_insert,mem_insert,mem_singleton] at he
  rcases he with hf|hg|hm
  · rw [hf] at hu
    exact False.elim (A.no_spoke h hsp A.outer hu)
  · have hyx := (show G.Adj x y from triangle_subset_edges G ht (by simp : s(x,y) ∈ _)).ne
    rw [Sym2.eq_iff] at hg
    grind only
  · rw [hm] at hu
    exact False.elim (A.empty _ ⟨A.outer,_,hsp.nonbase,hu⟩)

end Giant
end Tuza.ColorPlan
