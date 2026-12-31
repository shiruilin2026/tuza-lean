import Tuza.ExtendedBook

/-! # An exterior single anchoring a released book -/
namespace Tuza
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T U : Edges V}
    {e f d r : Sym2 V} {g : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

/-- Besides the two exterior triangles of an extended book, there is
a triangle sharing an edge with the triangle on the spine. This
additional triangle is edge-disjoint from the book and the triangle
on the closing edge. -/
def AnchoredBook (G : SimpleGraph V) (f d : Sym2 V) : Prop :=
  ∃ g, ValidGroup (triangles G) g ∧ g.card = 2 ∧ f ∈ fixedEdges g ∧ d ∈ closings G g ∧
    ∃ T ∈ triangles G, f ∈ T ∧ ¬ T ⊆ insert d (support g) ∧
    ∃ U ∈ triangles G, d ∈ U ∧ Disjoint U (support g) ∧
    ∃ S ∈ triangles G, Disjoint S (support g) ∧ d ∉ S ∧ Disjoint U S ∧
    ∃ e ∈ S, e ∈ T ∧ e ≠ f ∧ e ≠ d

theorem anchored_extended (A : AnchoredBook G f d) : ExtendedBook G f d := by
  obtain ⟨g,hg,hc,hf,hd,T,ht,hft,hnt,U,hu,hdu,hug,_⟩ := A
  exact ⟨g,hg,hc,hf,hd,⟨T,ht,hft,hnt⟩,U,hu,hdu,hug⟩

namespace ColorPlan
include h

theorem anchored_target_face (hs : {S} ∈ F) (hds : d ∉ S) (hg : g ∈ C.release) (hd : d ∈ closings G g) :
    ∃ U ∈ triangles G, d ∈ U ∧ Disjoint U (support g) ∧ Disjoint U S := by
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary hg)
  obtain ⟨hf,hn⟩ := mem_sdiff.mp ho
  by_cases hm : d ∈ occupied F
  · obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp hm
    have hne : j ≠ g := by rintro rfl; exact (mem_closings.mp hd).2.1 hdj
    obtain ⟨U,hu,hdu⟩ := mem_biUnion.mp hdj
    have hjs : j ≠ {S} := by
      rintro rfl
      exact hds (by simpa using hdj)
    refine ⟨U,(h.feasible.valid _ hj).subset hu,hdu,
      (h.feasible.disjoint hj hf hne).mono_left
        (fun _ he => mem_biUnion.mpr ⟨_,hu,he⟩),?_⟩
    have hh : Disjoint (support j) S := by
      simpa only [Function.onFun,support_singleton] using h.feasible.disjoint hj hs hjs
    exact hh.mono_left (fun _ he => mem_biUnion.mpr ⟨_,hu,he⟩)
  have hx : d ∈ supplement G F :=
    mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hf,hc⟩,hd⟩,
      fun hh => hm (core_subset F hh)⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (C.covers.symm ▸ mem_sdiff.mpr ⟨hx,hm⟩ :
    d ∈ C.B.image C.extra)
  obtain ⟨hjF,hjc⟩ := mem_filter.mp (C.sub hj)
  obtain ⟨a,b,x,y,hje,hdxy,hU,_⟩ := (h.feasible.valid _ hjF).block_faces hjc (C.closes j hj).1
  refine ⟨_,hU,by rw [hdxy]; simp [tri],?_⟩
  have hjg : j ≠ g := by rintro rfl; exact hn hj
  have hdis := h.feasible.disjoint hjF hf hjg
  have hsub : tri x y a ⊆ insert (C.extra j) (support j) := by
    rw [hdxy,hje,support_pair]
    simp [tri,insert_subset_iff,Sym2.eq_swap]
  refine ⟨(disjoint_insert_left.mpr ⟨(mem_closings.mp hd).2.1,hdis⟩).mono_left hsub,?_⟩
  have hjs : j ≠ {S} := by rintro rfl; simp at hjc
  have hh : Disjoint (support j) S := by
    simpa only [Function.onFun,support_singleton] using h.feasible.disjoint hjF hs hjs
  exact (disjoint_insert_left.mpr ⟨hds,hh⟩).mono_left hsub

theorem Calls.anchored_book (A : C.Calls f d) (hs : {S} ∈ F) (he : e ∈ S)
    (ht : T ∈ triangles G) (het : e ∈ T) (hft : f ∈ T) : AnchoredBook G f d := by
  have hds : d ∉ S := fun hh =>
    C.calls_free h.feasible A (mem_biUnion.mpr ⟨_,C.single_ordinary hs,by simpa using hh⟩)
  obtain ⟨g,hg,hf,hd⟩ := A
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary hg)
  have hgF := (mem_sdiff.mp ho).1
  have hsg : Disjoint S (support g) := by
    have hne : {S} ≠ g := by rintro rfl; simp at hc
    simpa only [Function.onFun,support_singleton] using h.feasible.disjoint hs hgF hne
  have heg := disjoint_left.mp hsg he
  have hed : e ≠ d := fun h => hds (h ▸ he)
  have hef : e ≠ f := fun h => heg (h.symm ▸ fixed_subset _ hf)
  obtain ⟨U,hu,hdu,hug,hus⟩ := anchored_target_face h hs hds hg hd
  refine ⟨g,h.feasible.valid _ hgF,hc,hf,hd,T,ht,hft,?_,U,hu,hdu,hug,S,
    (h.feasible.valid _ hs).subset (mem_singleton_self _),hsg,hds,hus,e,he,het,hef,hed⟩
  exact fun H => (mem_insert.mp (H het)).elim hed heg

end ColorPlan
end
end Tuza
