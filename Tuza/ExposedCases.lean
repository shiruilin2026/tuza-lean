import Tuza.OmittedSet
import Tuza.RemainderEdge
import Tuza.FinalOmissions

/-! # Reduction of the exposed triangle problem

Two geometric exclusions from Lemma 5.1 remain separate hypotheses.
The other cases are discharged directly for the original graph.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {E T : Finset (Sym2 V)} {e f g : Sym2 V}
  (L : C.OmittedSet E) (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

def OrdinarySpoke (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∃ b ∈ books (F \ C.B), e ∈ support b ∧ e ∉ core (F \ C.B)

/-- The two cases of Lemma 5.1 without block edges. -/
structure MultipleExclusions (C : ColorPlan G F) (E : Finset (Sym2 V)) : Prop where
  triple : ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, {e,f,g} ∉ triangles G
  pair : ∀ e ∈ E, ∀ f ∈ E, ∀ g, C.OrdinarySpoke g → {e,f,g} ∉ triangles G

/-- Lists with at most one omission on any triangle require no simultaneous
exchange. This always includes a single proposed omission. -/
theorem multiple_of_sparse (C : ColorPlan G F)
    (h : ∀ T ∈ triangles G, (T ∩ E).card ≤ 1) : C.MultipleExclusions E := by
  have no (e) (he : e ∈ E) (f) (hf : f ∈ E) (g) (ht : {e,f,g} ∈ triangles G) : False := by
    obtain rfl := card_le_one.mp (h _ ht) e (by simp [he]) f (by simp [hf])
    have hh := triangles_triple G _ ht
    rw [insert_idem] at hh
    exact (by decide : ¬(3 : ℕ) ≤ 2) (hh ▸ (card_le_two : ({e,g} : Finset _).card ≤ 2))
  exact ⟨fun e he f hf g _ => no e he f hf g,fun e he f hf g _ => no e he f hf g⟩

namespace OmittedSet

include L h hinj in
theorem remaining (he : e ∈ E) (ht : {e,f,g} ∈ triangles G)
    (hf : f ∉ core F \ E) (hg : g ∉ core F \ E) :
    g ∈ E ∨ C.OrdinarySpoke g := by
  rcases C.remainder_edge h.feasible hg with hu|⟨k,hk⟩|hu
  · exact .inl hu
  · exfalso
    rcases C.remainder_edge h.feasible hf with hv|⟨l,hl⟩|⟨b,hb,hfb,hn⟩
    · exact L.not_loose h hinj he (.inl hv) ht hk
    · exact C.no_two_loose h (C.eligible_nonbase h (L.eligible _ he)) ht hl hk
    · exact L.not_loose h hinj he
        (.inr ⟨support_subset_occupied (mem_filter.mp hb).1 hfb,hn⟩) ht hk
  exact .inr hu

include L h hinj in
theorem spokes (H : C.MultipleExclusions E) (he : e ∈ E)
    (ht : {e,f,g} ∈ triangles G) (hf : f ∉ core F \ E) (hg : g ∉ core F \ E) :
    C.OrdinarySpoke f ∧ C.OrdinarySpoke g := by
  have ht' : {e,g,f} ∈ triangles G := by rw [pair_comm g f]; exact ht
  rcases L.remaining h hinj he ht' hg hf with h₁|h₁ <;>
    rcases L.remaining h hinj he ht hf hg with h₂|h₂
  · exact False.elim (H.triple e he f h₁ g h₂ ht)
  · exact False.elim (H.pair e he f h₁ g h₂ ht)
  · exact False.elim (H.pair e he g h₂ f h₁ ht')
  · exact ⟨h₁,h₂⟩

include L h hinj in
/-- All exposed triangles are ordinary choices or use the closing
of the book that supplies both spokes. -/
theorem exposed (H : C.MultipleExclusions E) (ht : T ∈ triangles G)
    (hm : ¬ Disjoint T (core F)) (hd : Disjoint T (core F \ E)) :
    ∃ x y d, T = tri x y d ∧ s(x,y) ∈ E ∧
      ((∃ b ∈ books (F \ C.B), s(x,y) ∈ closings G b) ∨
        ∃ i j, C.OrdinaryChoice x y d i j) := by
  obtain ⟨e,he,hc⟩ := not_disjoint_iff.mp hm
  have heE : e ∈ E := by_contra fun hn =>
    disjoint_left.mp hd he (mem_sdiff.mpr ⟨hc,hn⟩)
  induction e using Sym2.ind with | h x y =>
  obtain ⟨u,v,w,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  obtain ⟨d,hT⟩ := page_form he
  refine ⟨x,y,d,hT,heE,?_⟩
  rw [hT] at ht hd
  have ht' := ht
  rw [book_sides] at ht' hd
  obtain ⟨⟨i,hi,hxi,hxn⟩,j,hj,hyj,hyn⟩ := L.spokes h hinj H heE ht'
    (disjoint_left.mp hd (by simp)) (disjoint_left.mp hd (by simp))
  by_cases hij : i = j
  · subst j
    obtain ⟨S,hs,he,_⟩ := L.eligible _ heE
    have hiF : i ∈ books F := mem_filter.mpr
      ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    exact .inl ⟨i,hi,h.feasible.same_book_closing hs he hiF hxi hyj ht'⟩
  exact .inr ⟨i,j,ht,hi,hj,hij,hxi,hyj,hxn,hyn⟩

end OmittedSet
end Tuza.ColorPlan
