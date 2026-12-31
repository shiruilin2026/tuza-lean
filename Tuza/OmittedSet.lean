import Tuza.ListBounds

/-! # Simultaneous omissions and loose edges

An unused edge has no basic witness. For a latent edge, the only
basic witness uses the unique paired exterior edge of its fan and
a single partner. These two facts control loose edges even when
several omitted edges occur in the same triangle.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S : Finset (Sym2 V)}
    {e f g a b c l k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
variable {E : Finset (Sym2 V)}

/-- The local conditions on the edges chosen for omission, before
the exclusion of triangles with several omitted edges. -/
structure OmittedSet (C : ColorPlan G F) (E : Finset (Sym2 V)) : Prop where
  eligible : ∀ e ∈ E, C.Eligible e
  single : ∀ e ∈ E, ∀ k, C.BasicKey e k →
    ∃ P : Finset (Sym2 V), {P} ∈ F ∧ ∃ w ∈ P, {e,w,k} ∈ triangles G
  unique : ∀ e ∈ E, ∀ f ∈ E, ∀ k, C.BasicKey e k → C.BasicKey f k → e = f

namespace OmittedSet
variable {C} (L : C.OmittedSet E)

include L in
theorem sub : E ⊆ core F := by
  intro e he
  obtain ⟨S,hs,he,_⟩ := L.eligible _ he
  exact mem_biUnion.mpr ⟨_,hs,by simpa using he⟩

include L h hinj in
theorem not_loose (he : e ∈ E) (hf : f ∈ E ∨ (f ∈ occupied (F \ C.B) ∧ f ∉ core (F \ C.B)))
    (ht : {e,f,g} ∈ triangles G) (htg : C.Tag g k) : False := by
  have hx : f ∈ occupied (F \ C.B) \ bases (F \ C.B) := by
    rcases hf with he|⟨ho,hn⟩
    · exact C.eligible_nonbase h (L.eligible _ he)
    · refine mem_sdiff.mpr ⟨ho,fun hm => ?_⟩
      obtain ⟨b,hb,hbf⟩ := mem_biUnion.mp hm
      exact hn (mem_biUnion.mpr ⟨_,(mem_filter.mp hb).1,hbf⟩)
  have hb := (C.eligible_basic h hinj (L.eligible _ he)
    (c := k) (.inl ⟨f,hx,g,htg,ht⟩)).1
  rcases hf with hf|⟨_,hn⟩
  · have ht' : {f,e,g} ∈ triangles G := by rw [insert_comm]; exact ht
    have hb' := (C.eligible_basic h hinj (L.eligible _ hf)
      (c := k) (.inl ⟨e,C.eligible_nonbase h (L.eligible _ he),g,htg,ht'⟩)).1
    obtain rfl := L.unique _ he _ hf _ hb hb'
    have h₃ := triangles_triple G _ ht
    rw [insert_idem] at h₃
    have : ({e,g} : Finset _).card ≤ 2 := card_le_two
    omega
  · obtain ⟨P,hp,w,hw,hu⟩ := L.single _ he _ hb
    rw [C.exterior_tag htg hb.1] at ht
    obtain rfl := partner_of_same_red ht hu
    exact hn (mem_biUnion.mpr ⟨_,C.single_ordinary hp,by simpa using hw⟩)

end OmittedSet
end Tuza.ColorPlan
