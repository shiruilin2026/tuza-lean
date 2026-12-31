import Tuza.Exterior
import Tuza.Cut
import Tuza.Residual

/-!
# Unconditional consequences of the basic coloring

The preliminary cut uses no released bases. Combining it with the
nine-edge residual cover gives a bound independent of the remaining
claims in the manuscript.
-/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)}

/-- Equation (price) before the distinct-closing saving:
the basic cut costs at most 5/2 per single and 3 per book. -/
theorem IsOptimal.basic_cut (h : IsOptimal (triangles G) F) :
    2 * coveringNumber G ≤ 5 * F.card + (books F).card := by
  cases isEmpty_or_nonempty V with
  | inl hempty =>
    have ht : coveringNumber G ≤ 0 := (coveringNumber_le_iff G _).mpr
      ⟨∅, ⟨by simp, fun x => isEmptyElim x⟩,by simp⟩
    omega
  | inr hn =>
    obtain ⟨K,extra,hK,hex,hinj,hc⟩ := h.feasible.select_blocks hn
    obtain ⟨L,R,hlr,hcorr⟩ := h.corrections
    have hsub : bases (F \ K) ⊆ extended G F :=
      fun _ he => mem_union_left _ (in_old_support (bases_subset _ he))
    have hcut := cut_bound (G := G) (O := extended G F) (A := bases (F \ K))
      (L := L) (R := R) (by
        intro T ht
        by_cases hd : Disjoint T (bases (F \ K))
        · by_cases hs : T ⊆ extended G F
          · exact .inr (.inl hs)
          obtain ⟨r,hr,hout⟩ := not_subset.mp hs
          obtain ⟨S,hS,e,he,f,hf,hne,heq,hinc⟩ :=
            h.basic_contact hK hex hinj ht hr hout hd
          refine .inr (.inr ⟨e,mem_union_left _ (IsFeasible.single_sub hS he),
            f,mem_union_left _ hf,r,hne,heq,?_⟩)
          exact (hcorr S hS e he r hinc).imp_right Or.inr
        · exact .inl hd)
    rw [sdiff_eq_empty_iff_subset.mpr hsub,card_empty] at hcut
    omega

/-- Combining one copy of the deterministic inequality and two copies
of the basic cut. The unspent distinct closings are retained. -/
theorem IsOptimal.preliminary (h : IsOptimal (triangles G) F) :
    3 * coveringNumber G + ((books F).card - (supplement G F).card) ≤
      8 * F.card + 9 * (packingNumber G - F.card) := by
  have := h.basic_cut
  have := h.deterministic_nine
  have := h.feasible.supplement_card
  omega

/-- A graph theorem with no certificate hypotheses. -/
theorem bound27 (G : SimpleGraph V) :
    10 * coveringNumber G ≤ 27 * packingNumber G := by
  obtain ⟨F,h⟩ := exists_optimal (triangles G)
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have ha : (books F).card ≤ F.card := card_filter_le _ _
  have hc := h.basic_cut
  have hd := h.preliminary
  omega

/-- The sharper coefficient holds outright if the optimum has few books. -/
theorem IsOptimal.bound49_of_few (h : IsOptimal (triangles G) F)
    (hc : 10 * (books F).card + packingNumber G ≤ 50 * (packingNumber G - F.card)) :
    Bound49 G := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have := h.basic_cut
  unfold Bound49
  omega

end Tuza
