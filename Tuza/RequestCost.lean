import Tuza.Transversals

/-! # Score accounting for a simultaneous exchange

A group with one nonfixed edge requested can keep a page. Two or more
requests allow us to discard the group altogether. Charging one per
request plus two per pair bounds the loss by five on three requests.
The pools used for the replacements can include a rotated closing. -/
namespace Tuza.Request
open Finset
variable {E : Type*} [DecidableEq E] {H P : Finset (Finset E)} {F : GroupFamily E}
  {g : PageGroup E} {X Z : Finset E}

def loss (n : ℕ) := n + 2 * (n / 2)

lemma loss_add {a b c : ℕ} (h : a + b ≤ c) : loss a + loss b ≤ loss c := by
  unfold loss
  omega

/-- A replacement of the same score is available before we receive requests. -/
lemma trim (h : ValidGroup H g) (hn : Disjoint X (fixedEdges g)) :
    ∃ A : GroupFamily E, IsFeasible H A ∧ occupied A ⊆ support g \ X ∧
      score {g} ≤ score A + loss X.card := by
  by_cases h0 : X.card = 0
  · rw [card_eq_zero.mp h0,sdiff_empty]
    exact ⟨{g},h.feasible,by simp [occupied],Nat.le_add_right _ _⟩
  by_cases h1 : X.card = 1
  · obtain ⟨e,rfl⟩ := card_eq_one.mp h1
    have ha : ∃ t ∈ g, e ∉ t := by
      by_contra! hall
      obtain ⟨t,ht⟩ := h.nonempty
      exact disjoint_left.mp hn (mem_singleton_self _) (mem_fixed_iff.mpr
        ⟨subset_support ht (hall _ ht),hall⟩)
    obtain ⟨t,ht,he⟩ := ha
    have hv : ValidGroup H {t} := .inl ⟨t,h.subset ht,rfl⟩
    refine ⟨{{t}},hv.feasible,?_,?_⟩
    · simp only [occupied,singleton_biUnion,support_singleton]
      intro x hx
      exact mem_sdiff.mpr ⟨subset_support ht hx,fun h' => he (mem_singleton.mp h' ▸ hx)⟩
    · rw [score_single,score_unit,card_singleton]
      unfold loss
      split <;> omega
  · refine ⟨∅,feasible_empty H,by simp [occupied],?_⟩
    rw [score_unit]
    unfold loss
    split <;> omega

/-- Combine independently chosen replacements, accounting only for the
requested edges belonging to each original group. -/
theorem combine (h3 : TripleSystem H) (h : IsFeasible H F)
    (pool : PageGroup E → Finset E)
    (hdis : (F : Set (PageGroup E)).PairwiseDisjoint pool)
    (local_ok : ∀ g ∈ F, ∃ A : GroupFamily E, IsFeasible H A ∧ occupied A ⊆ pool g ∧
      score {g} ≤ score A + loss (support g ∩ Z).card) :
    ∃ A : GroupFamily E, IsFeasible H A ∧ occupied A ⊆ F.biUnion pool ∧
      score F ≤ score A + loss (occupied F ∩ Z).card := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅,feasible_empty H,by simp [occupied],Nat.le_add_right _ _⟩
  | @insert g F hg ih =>
    have hs : F ⊆ insert g F := subset_insert _ _
    have hm : g ∈ insert g F := mem_insert_self _ _
    obtain ⟨A,ha,hpa,hsa⟩ := local_ok g hm
    obtain ⟨B,hb,hpb,hsb⟩ := ih (h.mono hs) (fun _ hi _ hj hn => hdis (hs hi) (hs hj) hn)
      (fun i hi => local_ok i (hs hi))
    have hd : Disjoint (pool g) (F.biUnion pool) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      exact fun i hi => hdis hm (hs hi) (fun he => hg (he.symm ▸ hi))
    have hab := hd.mono hpa hpb
    have hsup : Disjoint (support g) (occupied F) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      exact fun i hi => h.disjoint hm (hs hi) (fun he => hg (he.symm ▸ hi))
    refine ⟨A ∪ B,ha.union hb hab,?_,?_⟩
    · rw [occupied_union,show insert g F = {g} ∪ F by simp,union_biUnion,singleton_biUnion]
      exact union_subset_union hpa hpb
    · have eq : insert g F = {g} ∪ F := by simp
      rw [eq,score_union (disjoint_singleton_left.mpr hg),
        score_union (ha.disjoint_of_occupied h3 hab)]
      have hh : (support g ∩ Z).card + (occupied F ∩ Z).card ≤
          (occupied ({g} ∪ F) ∩ Z).card := by
        rw [occupied_union,union_inter_distrib_right]
        have hc : occupied {g} = support g := by simp [occupied]
        rw [hc,card_union_of_disjoint (hsup.mono inter_subset_left inter_subset_left)]
      have := loss_add hh
      omega

end Tuza.Request

namespace Tuza.Request
open Finset
variable {E : Type*} [DecidableEq E] {H P : Finset (Finset E)} {F : GroupFamily E}
  {S Z : Finset E}

/-- A new packing of three cannot be paid for by deleting one single
and sending only three requests. The matching between different rotated
groups and their new base edges is expressed by disjointness of extras. -/
theorem obstruction (h3 : TripleSystem H) (h : IsOptimal H F) (hs : {S} ∈ F)
    (hp : IsPacking H P) (hc : P.card = 3) (hz : Z.card ≤ 3)
    (extra : PageGroup E → Finset E)
    (hex : ∀ g ∈ F \ {{S}}, extra g ⊆ Z \ P.biUnion id)
    (hd : (↑(F \ {{S}}) : Set (PageGroup E)).PairwiseDisjoint extra)
    (hchange : ∀ g ∈ F \ {{S}}, ∃ j, ValidGroup H j ∧ score {j} = score {g} ∧
      Disjoint (support g ∩ Z) (fixedEdges j) ∧
      ∀ a ∈ support j, a ∈ extra g ∨ (a ∈ support g ∧ (a ∈ P.biUnion id → a ∈ Z))) :
    False := by
  let pool (g : PageGroup E) := (support g \ (Z ∪ P.biUnion id)) ∪ extra g
  have hpool : (↑(F \ {{S}}) : Set (PageGroup E)).PairwiseDisjoint pool := by
    intro g hg j hj hne
    have hdist := h.feasible.disjoint (mem_sdiff.mp hg).1 (mem_sdiff.mp hj).1 hne
    have hx := (hex _ hg).trans sdiff_subset
    have hy := (hex _ hj).trans sdiff_subset
    refine disjoint_left.mpr ?_
    intro a ha hb
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact disjoint_left.mp hdist (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
    · exact (mem_sdiff.mp ha).2 (mem_union_left _ (hy hb))
    · exact (mem_sdiff.mp hb).2 (mem_union_left _ (hx ha))
    · exact disjoint_left.mp (hd hg hj hne) ha hb
  have hl (g) (hg : g ∈ F \ {{S}}) :
      ∃ A : GroupFamily E, IsFeasible H A ∧ occupied A ⊆ pool g ∧
        score {g} ≤ score A + loss (support g ∩ Z).card := by
    obtain ⟨j,hv,hj,hfree,hav⟩ := hchange _ hg
    obtain ⟨A,ha,hsub,hscore⟩ := trim hv hfree
    refine ⟨A,ha,?_,hj ▸ hscore⟩
    intro a ha'
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (hsub ha')
    rcases hav a hm with hx|⟨ho,himp⟩
    · exact mem_union_right _ hx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ho,fun hb =>
        hn (mem_inter.mpr ⟨ho,(mem_union.mp hb).elim id himp⟩)⟩)
  obtain ⟨A,ha,hm,hscore⟩ := combine h3 (h.feasible.mono sdiff_subset) pool hpool hl
  have hsep : Disjoint (occupied A) (occupied (allSingles P)) := by
    rw [occupied_allSingles]
    refine disjoint_left.mpr ?_
    intro a ha' hp'
    obtain ⟨g,hg,hg'⟩ := mem_biUnion.mp (hm ha')
    rcases mem_union.mp hg' with hf|hf
    · exact (mem_sdiff.mp hf).2 (mem_union_right _ hp')
    · exact (mem_sdiff.mp (hex _ hg hf)).2 hp'
  have hm := h.maximal (ha.union hp.feasible hsep)
  rw [score_union (ha.disjoint_of_occupied h3 hsep),score_allSingles,hc] at hm
  have he : score {{S}} + score (F \ {{S}}) = score F := by
    rw [← score_union disjoint_sdiff_self_right,union_sdiff_of_subset (singleton_subset_iff.mpr hs)]
  rw [score_single] at he
  have hz' : (occupied (F \ {{S}}) ∩ Z).card ≤ 3 := (card_le_card inter_subset_right).trans hz
  unfold loss at hscore
  omega

end Tuza.Request
