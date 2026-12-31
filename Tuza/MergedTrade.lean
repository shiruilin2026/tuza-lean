import Tuza.OppositeTrade
import Tuza.TwoBaseContacts
import Tuza.SpokeBlocked

/-! # Exchanges at two joined singles (§9)

Deleting two singles for three independent triangles leaves room to
spend two points on the adjustment. We keep the score hypothesis
general to allow the same exchange at a single.
-/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P : Finset (Finset (Sym2 V))} {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

include h in
theorem IsOptimal.forced_requests
    (hs : D ⊆ F) (hp : IsPacking (triangles G) P) (hc : score D + 3 ≤ 3 * P.card)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e = f ∨ e = g) :
    ¬ Avoidable F {f,g} := by
  intro ha
  have hq := h.exchange_avoidable (triangles_triple G) hs hp.feasible
    (X := {f,g}) (fun i hi => ha i (mem_sdiff.mp hi).1) (by
      rw [occupied_allSingles]
      intro x hx hm
      simpa only [mem_insert,mem_singleton] using
        (ho x hx (in_old_support hm)).resolve_left (disjoint_right.mp
          (h.feasible.disjoint_parts hs) hm))
  rw [score_allSingles] at hq
  have : ({f,g} : Finset _).card ≤ 2 := card_le_two
  omega

include h in
theorem IsOptimal.turn_forced_requests
    (hs : D ⊆ F) (hp : IsPacking (triangles G) P) (hc : score D + 3 ≤ 3 * P.card)
    (hi : i ∈ books F) (hne : i ∉ D) (hd : d ∈ closings G i)
    (hdp : d ∉ P.biUnion id) (hdg : d ≠ g)
    (ho : ∀ e ∈ P.biUnion id, e ∈ occupied F → e ∈ occupied D ∨ e ∈ fixedEdges i ∨ e = g) :
    ¬ Avoidable F {d,g} := by
  intro ha
  have h3 := triangles_triple G
  obtain ⟨hi,hic⟩ := mem_filter.mp hi
  obtain ⟨j,hj,hsub,hfix,hg,hsc⟩ := (h.feasible.valid _ hi).turn_past hic hd hdg
  have hdis : Disjoint (P.biUnion id) (support j) := by
    apply disjoint_left.mpr
    intro e he hej
    have hei := (mem_insert.mp (hsub hej)).resolve_left (fun hh => hdp (hh ▸ he))
    rcases ho e he (support_subset_occupied hi hei) with hm|hm|rfl
    · exact disjoint_left.mp (h.feasible.disjoint_parts hs) hm
        (support_subset_occupied (mem_sdiff.mpr ⟨hi,hne⟩) hei)
    · exact disjoint_left.mp hfix hej hm
    · exact hg hej
  obtain ⟨ht,htc⟩ := hp.feasible.paste_score h3 hj.feasible (by
    rw [occupied_allSingles,occupied_singleton]; exact hdis)
  let R := D ∪ {i}
  have hR : R ⊆ F := union_subset hs (singleton_subset_iff.mpr hi)
  have hcost : score R = score D + 4 := by
    unfold R
    rw [score_union (disjoint_singleton_right.mpr hne),score_unit,ite_eq_left hic]

  have hrest := h.feasible.disjoint_parts hR
  have his : support i ⊆ occupied R := support_subset_occupied (by simp [R])
  have hds : occupied D ⊆ occupied R := occupied_mono subset_union_left
  let Z := {d,g} ∩ occupied (F \ R)
  have hav : Avoidable (F \ R) Z := by
    intro a hh
    obtain ⟨v,hv,hv'⟩ := ha a (mem_sdiff.mp hh).1
    exact ⟨v,hv,hv'.mono_left inter_subset_left⟩
  have hle := h.exchange_avoidable h3 hR ht hav (by
    rw [occupied_union,occupied_allSingles,occupied_singleton]
    intro x hx hxo
    refine mem_inter.mpr ⟨?_,hxo⟩
    have hn := disjoint_right.mp hrest hxo
    rcases mem_union.mp hx with hx|hx
    · rcases ho x hx (in_old_support hxo) with hh|hh|hh
      · exact (hn (hds hh)).elim
      · exact (hn (his (fixed_subset _ hh))).elim
      · simp [hh]
    exact mem_insert.mpr (.inl ((mem_insert.mp (hsub hx)).resolve_right fun hm => hn (his hm))))
  have hcharge : Z.card + (if g ∈ support i then 1 else 0) ≤ 2 := by
    by_cases hgi : g ∈ support i
    · have hz : Z ⊆ {d} := by
        intro x hx
        obtain ⟨hx,hxo⟩ := mem_inter.mp hx
        exact mem_singleton.mpr ((mem_insert.mp hx).resolve_right fun hxg =>
          disjoint_left.mp hrest (his hgi) (mem_singleton.mp hxg ▸ hxo))
      have := card_le_card hz
      rw [card_singleton] at this
      rw [ite_eq_left hgi]
      omega
    rw [ite_eq_right hgi,Nat.add_zero]
    exact (card_le_card inter_subset_left).trans card_le_two
  rw [htc,score_allSingles,hcost] at hle
  omega

end Tuza

