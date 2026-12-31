import Tuza.FairNormalization
import Tuza.Transversals

/-! # The structural hypotheses away from released bases -/

namespace Tuza.ColorPlan
open Finset Sym2 FullCut
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {S T : Edges V} (C : ColorPlan G F)

/-- A contact always contains an ordinary support edge, hence it is
outside the four faces of every block. -/
theorem contact_nonface (h : IsFeasible (triangles G) F) (hc : C.Contact T) : C.Nonface T := by
  obtain ⟨_,_,_,e,he,f,_,heq,_⟩ := hc
  obtain ⟨g,hg,he'⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
  intro i hi hsub
  exact disjoint_left.mp (C.rest_disjoint h hg hi) he' (hsub (by simp [heq]))

/-- Contacts on two books must use a released base. -/
theorem contact_meets (h : IsOptimal (triangles G) F) (ht : T ∈ triangles G)
    (hc : C.Contact T) (hb : Disjoint T (bases (F \ C.B))) :
    ∃ S : Edges V, {S} ∈ F ∧ ¬Disjoint T S := by
  have hn := C.contact_nonface h.feasible hc
  obtain ⟨r,hr,hred,_⟩ := hc
  obtain ⟨S,hs,e,he,f,_,_,heq,_⟩ := C.marked_contact h ht hn hb hr hred
  exact ⟨S,(mem_sdiff.mp hs).1,not_disjoint_iff.mpr ⟨e,by simp [heq],he⟩⟩

/-- In a transversal some partner uses an ordinary base. -/
theorem transversal_base (h : IsOptimal (triangles G) F) (hs : {S} ∈ F)
    {p : S → Edges V} {k : S → Sym2 V} (hp : C.Transversal S p k) :
    ∃ i, ¬ Disjoint (p i) (bases (F \ C.B)) := by
  by_contra! hn
  choose f hf r hr ht he using fun i => (hp.2 i).2.2.2.2
  apply C.no_spoke_transversal (f := f) (r := r) h (C.single_ordinary hs) hp.1 hr
  · exact ht
  · intro a
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (hf a)).1,
      disjoint_left.mp (hn a) (by simp [he])⟩
  · intro a
    rw [← he]
    exact (hp.2 a).1

theorem structural_without_base_contacts (h : IsOptimal (triangles G) F)
    (hb : ∀ T ∈ triangles G, C.Contact T → Disjoint T (bases (F \ C.B))) :
    C.Structural := by
  have hn (S : Edges V) (hs : {S} ∈ F) (p : S → Edges V) (k : S → Sym2 V)
      (hp : C.Transversal S p k) : False := by
    obtain ⟨i,hi⟩ := C.transversal_base h hs hp
    exact hi (hb _ (hp.2 i).1 (hp.2 i).2.1)
  refine ⟨fun _ ht hc => C.contact_meets h ht hc (hb _ ht hc),
    fun S hs p k hp => False.elim (hn S hs p k hp),?_⟩
  rintro T _ _ S _ hs _ ⟨_,p,k,hp,_⟩ _
  exact False.elim (hn S hs p k hp)

theorem structural_no_releases (h : IsOptimal (triangles G) F) (he : C.release = ∅) :
    C.Structural := by
  have hb : C.compulsory = bases (F \ C.B) := by
    rw [compulsory,he,sdiff_empty]
    rfl
  apply C.structural_without_base_contacts h
  intro T _ hc
  obtain ⟨r,_,hr,e,he,f,hf,rfl,_⟩ := hc
  have hrn : r ∉ bases (F \ C.B) := fun h' => C.red_out h.feasible hr (bases_subset _ h')
  rw [← hb] at hrn ⊢
  simp only [disjoint_insert_left,disjoint_singleton_left]
  exact ⟨(mem_sdiff.mp he).2,(mem_sdiff.mp hf).2,hrn⟩

end Tuza.ColorPlan
