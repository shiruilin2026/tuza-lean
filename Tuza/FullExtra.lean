import Tuza.SpecialInput

/-! # Special bases in the full coloring (Lemma 7.2)

Both rotations can be performed together. The first removes the
single and frees the special base, the second exposes the released
base at a cost of at most one point. The two witnesses pay for this
cost with a strict gain.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q : PageGroup (Sym2 V)}
    {x y z u v w l t q : V} {r s d : Sym2 V} {T : Finset (Sym2 V)}

namespace SpecialInput
variable (J : C.SpecialInput P Q u v w x y z d)
include J

/-- Expose the two tags and keep the input outside the core. -/
theorem expose (h : IsOptimal (triangles G) F)
    (X : C.OpenTip x z t r) (Y : C.OpenTip y z q s)
    (hrs : C.Separate r s) (hrd : C.Separate r d) (hsd : C.Separate s d) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧ occupied H ⊆ extended G F ∧
      r ∉ occupied H ∧ s ∉ occupied H ∧ BaseOpening G H Q (tri u v w) s(u,v) d := by
  have hz (i) (hi : i ∈ C.B) : (({r,s,d} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have h₁ := hrs i hi
    have h₂ := hrd i hi
    have h₃ := hsd i hi
    refine card_le_one.mpr fun e he f hf => ?_
    simp only [mem_inter,mem_insert,mem_singleton] at he hf
    grind only
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_sparse h hz
  have hd : d ∉ core H := by
    intro hm
    have hh : d ∈ occupied (F \ C.B) := by_contra fun hn =>
      hfree d (by simp) hn (core_subset _ hm)
    obtain ⟨i,hi,hdi⟩ := mem_biUnion.mp hh
    obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp hm
    obtain rfl := ho.feasible.owner (hsub hi) hj hdi (fixed_subset _ hdj)
    exact C.calls_free h.feasible J.calls (mem_biUnion.mpr ⟨i,hi,hdj⟩)
  obtain ⟨_,hr⟩ := X.classed
  obtain ⟨_,hs⟩ := Y.classed
  obtain ⟨hi,hic⟩ := mem_filter.mp J.source_book
  refine ⟨H,ho,hsub,hback,hfree _ (by simp) (C.tag_out h.feasible hr),
    hfree _ (by simp) (C.tag_out h.feasible hs),mem_filter.mpr ⟨hsub hi,hic⟩,
    J.triangle,J.input,hd,J.misses_triangle h.feasible,?_⟩
  intro e he heo
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact .inl rfl
  · exact False.elim (J.exterior (hback heo))
  · exact .inr J.source

theorem disjoint (h : IsFeasible (triangles G) F) (X : C.Pick u w x y z l t r) :
    Disjoint (tri u v w) (tri l z t) := by
  have hv := support_subset_occupied (mem_filter.mp J.source_book).1 (fixed_subset _ J.source)
  exact J.toSpecialFrame.disjoint h X.side
    (fun he => ⟨X.avoid he,J.toSpecialFrame.missed_v h hv X.side X.witness he⟩)

theorem impossible (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z) : False := by
  obtain ⟨t,q,r,s,X,Y,hne,hrs,hrd,hsd⟩ := J.select h L
  obtain ⟨H,ho,hsub,hback,hr,hs,O⟩ := J.expose h X.witness Y.witness hrs hrd hsd
  obtain ⟨A,M⟩ := J.toClosingSite.rotate ho.feasible hsub
  obtain ⟨hq,hqc⟩ := mem_filter.mp O.book
  have hqA := M.keeps _ hq (J.books_ne h.feasible).symm (by rintro rfl; simp at hqc)
  obtain ⟨B,hB,hcost,hbo,hbs,hbf⟩ := O.release_after M.feasible hqA M.support M.core_sub
    (M.base _ J.base)
  have paid {l t r} (W : C.Pick u w x y z l t r) (hout : r ∉ occupied H)
      (hsep : C.Separate r d) :
      Disjoint (tri l z t) (occupied B) ∨ HasPartner B (tri l z t) := by
    have hd := J.misses_tip h W.side W.witness hsep
    rcases J.toClosingSite.paid h.feasible ho.feasible hsub M W.side
      (t := t) ⟨_,W.witness,hout⟩ with hd'|hp
    · exact .inl (Disjoint.mono_right hbo (disjoint_insert_right.mpr ⟨hd,hd'⟩))
    exact hp.restrict_away hd hB hbo hbs
  have hxy := X.witness.separate_demands Y.witness h.feasible J.single hne
  have hnt : tri x z t ≠ tri y z q := fun heq =>
    disjoint_left.mp hxy (tip_edge _ _ _) (heq ▸ tip_edge _ _ _)
  have hp := (empty_packing _).insert J.triangle (by simp)
  have hw := ((empty_packing _).insert Y.witness.triangle (by simp)).insert X.witness.triangle
    (by simpa using hxy)
  refine ho.gain_after_change (triangles_triple G) hB hp hw ?_ (by simpa using hbf)
    ?_ ?_ (.inr ?_)
  · simp [J.disjoint h.feasible X,J.disjoint h.feasible Y]
  · intro U hU
    simp only [mem_insert,notMem_empty,or_false] at hU
    rcases hU with rfl|rfl
    · exact paid X hr hrd
    exact paid Y hs hsd
  · simp [hnt]; have := M.score_eq; omega
  · simp [hnt]; have := M.score_eq; omega

end SpecialInput

namespace SpecialBooks
variable (M : C.SpecialBooks D)
include M

/-- A selected book is not already released. Its closing belongs
to a single and therefore to the ordinary core. -/
theorem unreleased (h : IsFeasible (triangles G) F) (hp : P ∈ D) : P ∉ C.release := by
  intro hr
  obtain ⟨x,y,z,hs,hc,_⟩ := M.site _ hp
  obtain ⟨d,hd,hout⟩ := C.input _ hr
  obtain ⟨hi,hic⟩ := mem_filter.mp (M.ordinary hp)
  have heq := card_le_one.mp ((h.valid _ (mem_sdiff.mp hi).1).closings_card hic) _ hd _ hc
  exact hout (heq.symm ▸ mem_biUnion.mpr ⟨_,C.single_ordinary hs,by simp [tri]⟩)

theorem compulsory (h : IsFeasible (triangles G) F) : bases D ⊆ C.compulsory := by
  intro e he
  obtain ⟨P,hp,hf⟩ := mem_biUnion.mp he
  have hm := (mem_filter.mp hp).1
  exact mem_biUnion.mpr ⟨P,mem_sdiff.mpr ⟨M.ordinary hm,M.unreleased h hm⟩,hf⟩

theorem disjoint_release (h : IsFeasible (triangles G) F) :
    Disjoint (bases D) (bases C.release) := by
  refine disjoint_left.mpr fun e he hr => ?_
  obtain ⟨P,hp,hf⟩ := mem_biUnion.mp he
  obtain ⟨Q,hq,hg⟩ := mem_biUnion.mp hr
  have hm := (mem_filter.mp hp).1
  have hn := (mem_filter.mp hq).1
  have heq := h.owner (mem_sdiff.mp (mem_filter.mp (M.ordinary hm)).1).1
    (mem_sdiff.mp (mem_filter.mp (C.ordinary hn)).1).1 (fixed_subset _ hf) (fixed_subset _ hg)
  exact M.unreleased h hm (heq.symm ▸ hn)

/-- Lemmas 7.1 and 7.2 together, stated on the oriented test triangle. -/
theorem compulsory_other (h : IsOptimal (triangles G) F) (ht : tri u v w ∈ triangles G)
    (hu : s(u,v) ∈ bases D) (he : s(u,w) ∉ extended G F) :
    s(v,w) ∈ C.compulsory \ bases D ∧ s(v,w) ∉ bases C.release := by
  obtain ⟨_,_,_,_,_,J,L⟩ := M.frame ht hu he
  have hn (Q) (hQ : Q ∈ C.release) (hf : s(v,w) ∈ fixedEdges Q) : False := by
    obtain ⟨d,hd,_⟩ := C.input _ hQ
    exact (show C.SpecialInput _ Q _ _ _ _ _ _ d from ⟨J,hQ,hf,hd⟩).impossible h L
  obtain ⟨hm,hout⟩ := mem_sdiff.mp (M.other_base h ht hu he)
  obtain ⟨Q,hq,hf⟩ := mem_biUnion.mp hm
  refine ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨Q,mem_sdiff.mpr ⟨hq,fun hh => hn _ hh hf⟩,hf⟩,hout⟩,?_⟩
  intro hr
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hr
  exact hn i (mem_filter.mp hi).1 hfi

/-- The full cut may leave the selected bases out of the compulsory
set whenever all noncrossing block edges are taken. -/
theorem full_extra (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hb : ¬ Disjoint T (bases D)) (he : ¬ T ⊆ extended G F) :
    Disjoint T (bases C.release) ∧ ¬ Disjoint T (C.compulsory \ bases D) := by
  obtain ⟨e,het,hed⟩ := not_disjoint_iff.mp hb
  obtain ⟨f,hft,hf⟩ := not_subset.mp he
  have heo : e ∈ occupied (F \ C.B) := by
    obtain ⟨P,hp,hep⟩ := mem_biUnion.mp (M.sub hed)
    exact support_subset_occupied (mem_filter.mp hp).1 (fixed_subset _ hep)
  have hne : e ≠ f := fun heq => hf (heq ▸ mem_union_left _ (in_old_support heo))
  obtain ⟨u,v,w,rfl,rfl,rfl⟩ := triangle_common_order ht het hft hne
  obtain ⟨hv,hvn⟩ := M.compulsory_other h ht hed hf
  refine ⟨?_,not_disjoint_iff.mpr ⟨_,by simp [tri],hv⟩⟩
  rw [book_sides,disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
  refine ⟨disjoint_left.mp (M.disjoint_release h.feasible) hed,?_,hvn⟩
  intro hm
  obtain ⟨P,hp,hfP⟩ := mem_biUnion.mp hm
  exact hf (mem_union_left _ (support_subset_occupied
    (mem_sdiff.mp (mem_filter.mp (C.ordinary (mem_filter.mp hp).1)).1).1 (fixed_subset _ hfP)))

end SpecialBooks
end Tuza.ColorPlan
