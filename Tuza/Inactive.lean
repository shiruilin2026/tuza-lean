import Tuza.LengthSelection
import Tuza.AllOmissions
import Tuza.BlockExclusions

/-! # Lemma 5.1 and the resulting repair bound -/
namespace Tuza
open Finset Sym2 Components
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {E Q : Finset (Sym2 V)}

namespace ColorPlan
def BlockEdge (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∃ i ∈ C.B, e ∈ C.zone i

include h hinj in
/-- The three forbidden triangle types, with omissions chosen by the
numerical list conditions of the paper. -/
theorem OmissionRule.inactive (L : C.OmissionRule E) :
    (∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, {e,f,g} ∉ triangles G) ∧
    (∀ e ∈ E, ∀ f ∈ E, ∀ g, C.OrdinarySpoke g ∨ C.BlockEdge g → {e,f,g} ∉ triangles G) ∧
    (∀ e ∈ E, ∀ f, C.BlockEdge f → ∀ g, C.OrdinarySpoke g ∨ C.BlockEdge g →
      {e,f,g} ∉ triangles G) := by
  have N := L.selection h hinj
  have H := N.multiple h hinj
  refine ⟨H.triple,?_,?_⟩
  · rintro e he f hf g (hg|⟨i,hi,hg⟩)
    · exact H.pair e he f hf g hg
    · exact fun ht => C.block_exclusions h hinj (N.localFacts.eligible e he) hi hg ht
        (.inl (N.localFacts.eligible f hf))
  · rintro e he f ⟨i,hi,hf⟩ g hg ht
    refine C.block_exclusions h hinj (N.localFacts.eligible e he) hi hf
      (f := g) (by rw [show ({e,g,f} : Finset _) = {e,f,g} by ext; simp; tauto]; exact ht) (.inr ?_)
    rcases hg with ⟨j,hj,hg,hc⟩|hg
    · exact .inl ⟨support_subset_occupied (mem_filter.mp hj).1 hg,hc⟩
    · exact .inr hg

end ColorPlan

theorem NormalBlocks.omission_saving {B O : GroupFamily (Sym2 V)} {C : ColorPlan G (B ∪ O)}
    (N : NormalBlocks G O B) (hi : C.DistinctInputs)
    (L : C.OmissionRule E) (hp : C.PaysChoices E Q) :
    5 * coveringNumber G + 7 * deficit (triangles G) + (supplement G (B ∪ O)).card +
      E.card ≤ 13 * packingNumber G + Q.card :=
  N.all_saving hi (L.selection N.optimal hi) hp

end Tuza

