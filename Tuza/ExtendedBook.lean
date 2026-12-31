import Tuza.ClaimExposure
import Tuza.Results

/-! # What a released base used at a single forces in the original graph -/
namespace Tuza
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T U : Edges V}
    {e f d r : Sym2 V} {g : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

/-- A book on two pages closed up to a four-clique. Both its spine and
the edge between the tips belong to triangles outside the clique. -/
def ExtendedBook (G : SimpleGraph V) (f d : Sym2 V) : Prop :=
  ∃ g, ValidGroup (triangles G) g ∧ g.card = 2 ∧ f ∈ fixedEdges g ∧ d ∈ closings G g ∧
    (∃ T ∈ triangles G, f ∈ T ∧ ¬ T ⊆ insert d (support g)) ∧
    ∃ U ∈ triangles G, d ∈ U ∧ Disjoint U (support g)

namespace ColorPlan
include h

theorem target_face (hg : g ∈ C.release) (hd : d ∈ closings G g) :
    ∃ U ∈ triangles G, d ∈ U ∧ Disjoint U (support g) := by
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary hg)
  obtain ⟨hf,hn⟩ := mem_sdiff.mp ho
  by_cases hm : d ∈ occupied F
  · obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp hm
    have hne : j ≠ g := by rintro rfl; exact (mem_closings.mp hd).2.1 hdj
    obtain ⟨U,hu,hdu⟩ := mem_biUnion.mp hdj
    exact ⟨U,(h.feasible.valid _ hj).subset hu,hdu,
      (h.feasible.disjoint hj hf hne).mono_left
        (fun _ he => mem_biUnion.mpr ⟨_,hu,he⟩)⟩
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
  exact (disjoint_insert_left.mpr ⟨(mem_closings.mp hd).2.1,hdis⟩).mono_left hsub

theorem Calls.extended_book (A : C.Calls f d) (hs : {S} ∈ F) (he : e ∈ S)
    (ht : T ∈ triangles G) (het : e ∈ T) (hft : f ∈ T) : ExtendedBook G f d := by
  have hn := C.calls_free h.feasible A
  obtain ⟨g,hg,hf,hd⟩ := A
  obtain ⟨ho,hc⟩ := mem_filter.mp (C.ordinary hg)
  refine ⟨g,h.feasible.valid _ (mem_sdiff.mp ho).1,hc,hf,hd,⟨_,ht,hft,?_⟩,
    target_face h hg hd⟩
  intro hsub
  rcases mem_insert.mp (hsub het) with rfl|hh
  · exact hn (mem_biUnion.mpr ⟨_,C.single_ordinary hs,by simpa using he⟩)
  exact book_not_single (C := C) h.feasible hs (mem_biUnion.mpr ⟨_,C.ordinary hg,hh⟩) he

end ColorPlan
end
end Tuza

