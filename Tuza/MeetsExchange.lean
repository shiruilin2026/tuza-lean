import Tuza.MarkedContacts
import Tuza.Normalize

/-! # Contact exchanges and the cost of requests

A replacement asks for some edges outside the removed groups. If each
affected group can keep a page, the cost is at most one point per
occupied request. This comparison also applies to exchanges introducing
an unoccupied edge.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {F R A B : GroupFamily E} {X : Finset E}

theorem IsFeasible.paste_score (h : IsFeasible H A) (h3 : TripleSystem H)
    (h' : IsFeasible H B) (hd : Disjoint (occupied A) (occupied B)) :
    IsFeasible H (A ∪ B) ∧ score (A ∪ B) = score A + score B :=
  ⟨h.union h' hd,score_union (h.disjoint_of_occupied h3 hd)⟩

theorem IsOptimal.request_cost (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : R ⊆ F) (ha : IsFeasible H A) (ho : occupied A ⊆ occupied R ∪ X)
    (hk : Avoidable (F \ R) X) :
    score A ≤ score R + (X ∩ occupied (F \ R)).card := by
  let D := touched (F \ R) X
  have hd : D ⊆ F \ R := filter_subset _ _
  have hf := h.feasible.mono (show F \ R ⊆ F from sdiff_subset)
  have hcount : D.card ≤ (X ∩ occupied (F \ R)).card := hf.card_touched X
  obtain ⟨P,hp,hc,hsel⟩ := (hf.mono hd).select_pages h3 (Disjoint X)
    (fun g hg => hk g (hd hg))
  have hsub : occupied (allSingles P) ⊆ occupied (F \ R) := by
    rw [occupied_allSingles]
    exact biUnion_subset.mpr fun u hu => Subset.trans (hsel _ hu).2 (occupied_mono hd)
  have hdis : Disjoint (occupied A) (occupied (allSingles P)) := by
    refine Disjoint.mono_left ho (disjoint_union_left.mpr
      ⟨(h.feasible.disjoint_parts hs).mono_right hsub,?_⟩)
    rw [occupied_allSingles]
    exact (disjoint_biUnion_right _ _ _).mpr fun u hu => (hsel _ hu).1
  obtain ⟨hnew,hscore⟩ := ha.paste_score h3 hp.feasible hdis
  have hj : R ∪ D ⊆ F := union_subset hs (Subset.trans hd sdiff_subset)
  have hrest : Disjoint (occupied (A ∪ allSingles P)) (occupied (F \ (R ∪ D))) := by
    have hparts := h.feasible.disjoint_parts hj
    rw [occupied_union]
    refine disjoint_union_left.mpr ⟨Disjoint.mono_left ho (disjoint_union_left.mpr
      ⟨hparts.mono_left (occupied_mono subset_union_left),?_⟩),?_⟩
    · rw [show F \ (R ∪ D) = (F \ R) \ D from sdiff_sdiff_left.symm]
      exact disjoint_untouched (F \ R) X
    · rw [occupied_allSingles]
      exact (disjoint_biUnion_left _ _ _).mpr fun u hu => hparts.mono_left
        (Subset.trans (hsel _ hu).2 (occupied_mono subset_union_right))
  have hcomp := (h.exchange h3 hj hnew hrest).1
  have hcost : score D ≤ 3 * D.card + D.card :=
    Nat.add_le_add_left (card_filter_le _ _) _
  have hrd : Disjoint R D := disjoint_sdiff.mono_right hd
  rw [hscore,score_allSingles,hc,score_union hrd] at hcomp
  omega

/-- Two replacement groups and a contact give a gain when their requests
can all be met. The unoccupied red edge has zero cost. -/
theorem IsOptimal.two_replacements (h : IsOptimal H F) (h3 : TripleSystem H)
    {g i j k : PageGroup E} {r : E} {T : Finset E}
    (hg : g ∈ F) (hi : i ∈ F) (ht : T ∈ H) (hr : r ∉ occupied F)
    (hj : ValidGroup H j) (hk : ValidGroup H k)
    (hjk : Disjoint (support j) (support k))
    (htj : Disjoint T (support j)) (htk : Disjoint T (support k))
    (hts : T ⊆ insert r (occupied {g,i}))
    (hjs : support j ⊆ occupied {g,i} ∪ X) (hks : support k ⊆ occupied {g,i} ∪ X)
    (hc : 9 + X.card ≤ 3 + score {j} + score {k}) :
    ¬Avoidable (F \ {g,i}) X := by
  intro hkeep
  have hvg : ValidGroup H {T} := .inl ⟨_,ht,rfl⟩
  obtain ⟨hj',hcj⟩ := hvg.feasible.paste_score h3 hj.feasible (by simpa using htj)
  obtain ⟨hnew,hck⟩ := hj'.paste_score h3 hk.feasible (by
    rw [occupied_union,occupied_singleton,occupied_singleton,occupied_singleton,support_singleton]
    exact disjoint_union_left.mpr ⟨htk,hjk⟩)
  have hs : ({g,i} : GroupFamily E) ⊆ F := insert_subset hg (singleton_subset_iff.mpr hi)
  have hfree : r ∉ occupied (F \ {g,i}) := fun he => hr (occupied_mono sdiff_subset he)
  have hav : Avoidable (F \ {g,i}) (insert r X) := by
    intro m hm
    obtain ⟨u,hu,hd⟩ := hkeep m hm
    exact ⟨_,hu,disjoint_insert_left.mpr ⟨fun he =>
      hfree (support_subset_occupied hm (subset_support hu he)),hd⟩⟩
  have hcomp := h.request_cost h3 hs hnew (X := insert r X) (by
    rw [occupied_union,occupied_union,occupied_singleton,occupied_singleton,occupied_singleton,
      support_singleton]
    have hinc : occupied {g,i} ∪ X ⊆ occupied {g,i} ∪ insert r X :=
      union_subset_union (Subset.refl _) (subset_insert _ _)
    exact union_subset (union_subset (Subset.trans hts
      (insert_subset (by simp) subset_union_left)) (Subset.trans hjs hinc))
      (Subset.trans hks hinc)) hav
  have hle : (insert r X ∩ occupied (F \ {g,i})).card ≤ X.card := by
    apply card_le_card
    intro e he
    exact (mem_insert.mp (mem_inter.mp he).1).resolve_left fun heq =>
      hfree (heq ▸ (mem_inter.mp he).2)
  have hcost : score {g,i} ≤ 8 := by
    have h2 : (books {g,i}).card ≤ 2 := (card_filter_le _ _).trans card_le_two
    have h2' : ({g,i} : GroupFamily E).card ≤ 2 := card_le_two
    unfold score
    omega
  rw [hck,hcj,score_single] at hcomp
  omega

end Tuza
