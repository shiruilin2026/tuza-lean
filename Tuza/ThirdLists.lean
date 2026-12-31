import Tuza.MultipleBills

/-! # From the actual third list to the two §17 configurations -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


open scoped Classical
namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r)
include A

theorem actual_short (ht : T ∈ C.fullTriangles g \ C.basicTriangles g) :
    ∃ b l t, C.SideBase S f g b l t ∧ T = {g,b,t} := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  obtain ⟨ht,b,hb,t,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  by_cases hc : b ∈ bases (F \ C.B)
  · obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hc
    have hi' := C.released_base hi hb hbi
    obtain ⟨l,hl,_⟩ := C.input _ hi'
    exact ⟨b,l,t,⟨A.second,A.fg.symm,ht,⟨i,hi',hbi,hl⟩,hr⟩,rfl⟩
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  have hh := mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,hc⟩
  obtain rfl := A.second_plain ⟨b,hh,t,hk,hr,ht⟩
  exact False.elim (hn (C.mem_basicTriangles.mpr
    ⟨ht,b,hh,t,by rw [C.exterior_tag hk A.basic.1]; exact A.basic.1,rfl⟩))

include h
theorem common_long (H : C.SideBase S f m a d r) (ht : T ∈ C.basicTriangles f) :
    ∃ U p q, C.CommonContact S U f p q ∧ q ∉ extended G F ∧ T = {f,p,q} := by
  obtain ⟨ht,p,hp,q,hq,rfl⟩ := C.mem_basicTriangles.mp ht
  have hn : q ≠ r := by
    rintro rfl
    exact A.missed h (.inr (H.exterior A.basic.1).2) (BasicKey.any ⟨hq,p,hp,ht⟩)
  obtain ⟨U,hU,hne,hpu⟩ := C.base_loose_single h A.single A.last A.first A.fm.symm
    (H.exterior A.basic.1).2 hp (.inl ⟨hq,rfl⟩ : C.Tag q q) ht hn
  exact ⟨U,p,q,⟨A.single,hU,hne.symm,A.first,hpu,.inl hq,ht⟩,hq,rfl⟩

include hinj
/-- For a shared-red third addition, any extra short contact isolates
at most one exceptional long triangle. Every other long basic incidence
has a certifying transversal. -/
theorem shared_lists (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t) :
    C.fullTriangles m = {{m,a,r}} ∧
    C.fullTriangles g \ C.basicTriangles g = {{g,b,t}} ∧
    C.Paired d l ∧ C.baseTriangles f = ∅ ∧
    (∀ T ∈ C.fullTriangles f, SinglePartner F S T) ∧
    (∀ T ∈ C.basicTriangles f, ∃ U p q, C.CommonContact S U f p q ∧ T = {f,p,q} ∧
      ¬ C.Dispensable U T ∧ (C.Dispensable S T ∨
      (q = t ∧ C.SharedRules S U f p t d ∧
        ∀ k, {g,k,r} ∈ triangles G → C.OrdinarySpoke k → ¬ C.NeedsPaid U p f t))) ∧
    ((C.basicTriangles f).filter (fun T => t ∈ T ∧ t ∉ extended G F)).card ≤ 1 := by
  refine ⟨A.singleton h H,A.one_short h hinj H A.basic.1 J,A.short_pair h hinj H A.basic.1 J,
    A.no_long_base h hinj H A.basic.1 J,fun _ ht => A.shared_single h hinj H J ht,?_,?_⟩
  · intro T ht
    obtain ⟨U,p,q,W,hq,rfl⟩ := A.common_long h H ht
    obtain ⟨hh,hn⟩ := A.shared_basic h hinj H J W hq
    refine ⟨_,_,_,W,rfl,hn,?_⟩
    rcases hh with rfl|hh
    · exact .inr ⟨rfl,A.permissions h hinj H J W hq⟩
    exact .inl hh
  have same {T} (ht : T ∈ (C.basicTriangles f).filter (fun T => t ∈ T ∧ t ∉ extended G F)) :
      ∃ p, T = {f,p,t} ∧ T ∈ triangles G := by
    obtain ⟨ht,hu,ho⟩ := mem_filter.mp ht
    obtain ⟨ht,p,hp,q,hq,rfl⟩ := C.mem_basicTriangles.mp ht
    rw [mem_insert,mem_insert,mem_singleton] at hu
    have hf := mem_union_left (supplement G F) (IsFeasible.single_sub A.single A.first)
    have hp' := mem_union_left (supplement G F) (in_old_support (mem_sdiff.mp hp).1)
    obtain rfl := (hu.resolve_left (ne_of_mem_of_not_mem hf ho).symm).resolve_left
      (ne_of_mem_of_not_mem hp' ho).symm
    exact ⟨p,rfl,ht⟩
  apply card_le_one.mpr
  intro T ht U hu
  obtain ⟨p,hp,ht⟩ := same ht
  obtain ⟨q,hq,hu⟩ := same hu
  exact contact_of_same_red ht hu hp hq

omit A in
/-- H is on the different tip. Its red and A's red each occur on
the long demand, at different vertices and distinct tips. -/
theorem different_shape (A : C.ThirdGrowth (tri u v x) s(u,v) s(v,x) s(u,x) r)
    (H : C.SideBase (tri u v x) s(u,v) s(u,x) a d t)
    (ho : t ∉ extended G F) (hn : t ≠ r) :
    ∃ y z, [u,v,x,y,z].Nodup ∧ r = s(v,y) ∧ t = s(u,z) ∧ a = s(x,z) ∧
      C.basicTriangles s(v,x) = {tri v x y} ∧
      C.basicTriangles s(u,v) = {tri u v y,tri u v z} ∧
      C.fullTriangles s(u,x) = {tri u x z} ∧
      (C.fullTriangles s(u,v) \ C.basicTriangles s(u,v)).card +
        (C.fullTriangles s(v,x) \ C.basicTriangles s(v,x)).card ≤ 1 := by
  obtain ⟨hB,hC,hcard⟩ := A.two_long h H ho hn
  have hs := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  obtain ⟨i,hi,he,hall⟩ := C.exterior_vertex h.feasible A.single A.second A.basic.any A.basic.1
  obtain ⟨j,hj,hf,hall'⟩ := C.exterior_vertex h.feasible A.single A.last
    (.inr (H.exterior ho).2) ho
  have he' := hall _ A.first hB.any
  have hf' := hall' _ A.first hC.any
  simp only [Sym2.mem_iff] at he hf he' hf'
  have hiv : i = v := by grind only
  have hju : j = u := by grind only
  subst i j
  obtain ⟨y,rfl⟩ := mk_from_mem hi
  obtain ⟨z,rfl⟩ := mk_from_mem hj
  have hneq : [u,v,x,y,z].Nodup := by
    have hr := A.basic.1
    obtain ⟨p,hp,hT⟩ := hB.2
    have hvy := (show G.Adj v y from triangle_subset_edges G hT (by simp : s(v,y) ∈ _)).ne
    have huz := (show G.Adj u z from triangle_subset_edges G H.triangle (by simp : s(u,z) ∈ _)).ne
    have hxn : x ≠ y := fun hh => hr (mem_union_left _ (IsFeasible.single_sub A.single
      (hh ▸ A.second)))
    have hxn' : x ≠ z := fun hh => ho (mem_union_left _ (IsFeasible.single_sub A.single
      (hh ▸ A.last)))
    have hvz : v ≠ z := fun hh => ho (mem_union_left _ (IsFeasible.single_sub A.single
      (hh ▸ A.first)))
    have huy : u ≠ y := by
      rintro rfl
      exact hr (mem_union_left _ (IsFeasible.single_sub A.single (by rw [eq_swap]; exact A.first)))
    have hyz : y ≠ z := by
      rintro rfl
      exact (show TicketOuter G F v y from
        ⟨triangle_subset_edges G hT (by simp : s(v,y) ∈ _),hr⟩).no_single_pair h C
          ⟨triangle_subset_edges G H.triangle (by simp : s(u,y) ∈ _),ho⟩
          (TicketSingle.rev ⟨_,A.single,A.first⟩)
    simp
    grind only
  simp at hneq
  have ha : a = s(x,z) := by
    obtain ⟨i,j,k,he,rfl,hr,_⟩ := named_contact H.triangle rfl
    rw [Sym2.eq_iff] at he hr ⊢
    grind only
  subst a
  refine ⟨y,z,by simpa using hneq,rfl,rfl,rfl,?_,?_,?_,A.one_extra h hinj H ho hn⟩
  · obtain ⟨p,hp,hT⟩ := A.basic.2
    have heq : p = s(x,y) := by
      obtain ⟨i,j,k,he,rfl,hr,_⟩ := named_contact hT rfl
      rw [Sym2.eq_iff] at he hr ⊢
      grind only
    subst p
    rw [book_sides,pair_comm (s(v,y)) (s(x,y))]
    ext T
    rw [mem_singleton]
    constructor
    · intro ht
      obtain ⟨ht,q,hq,s,hs,rfl⟩ := C.mem_basicTriangles.mp ht
      obtain rfl := A.unique _ ⟨hs,q,hq,ht⟩
      exact contact_of_same_red ht hT rfl rfl
    rintro rfl
    exact C.mem_basicTriangles.mpr ⟨hT,_,hp,_,A.basic.1,rfl⟩
  · symm
    apply eq_of_subset_of_card_le
    · obtain ⟨p,hp,hT⟩ := hB.2
      obtain ⟨q,hq,hU⟩ := hC.2
      have heq : p = s(u,y) := by
        obtain ⟨i,j,k,he,rfl,hr,_⟩ := named_contact hT rfl
        rw [Sym2.eq_iff] at he hr ⊢
        grind only
      have heq' : q = s(v,z) := by
        obtain ⟨i,j,k,he,rfl,hr,_⟩ := named_contact hU rfl
        rw [Sym2.eq_iff] at he hr ⊢
        grind only
      subst p q
      rw [book_sides,book_sides,pair_comm (s(u,z)) (s(v,z))]
      exact insert_subset (C.mem_basicTriangles.mpr ⟨hT,_,hp,_,hB.1,rfl⟩)
        (singleton_subset_iff.mpr (C.mem_basicTriangles.mpr ⟨hU,_,hq,_,ho,rfl⟩))
    rw [hcard,card_pair]
    intro hh
    obtain ⟨p,_,ht⟩ := hB.2
    have ht' : tri u v y ∈ triangles G := by
      obtain ⟨i,j,k,he,rfl,hr,hform⟩ := named_contact ht rfl
      have hu : i = u ∧ j = v ∧ k = y := by rw [Sym2.eq_iff] at he hr; grind only
      rwa [hform,hu.1,hu.2.1,hu.2.2] at ht
    have := tri_tip_inj ht' hh
    grind only
  rw [A.singleton h H,book_sides,pair_comm (s(u,z)) (s(x,z))]

end ThirdGrowth
end Tuza.ColorPlan
