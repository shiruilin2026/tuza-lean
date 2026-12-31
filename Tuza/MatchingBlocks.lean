import Tuza.MatchingRoot

/-!
# A bound on the excess over half a cut, by matching blocks

The endpoints of a maximal matching form a vertex cover. For each matched
pair in turn, put its two endpoints on one side and every unmatched vertex
on the other. Keep the other matched pairs crossing, independently. This
bounds the number of edges from that pair to unmatched vertices in terms
of the same cut surplus. Summing these bounds controls the whole graph.
-/

namespace Tuza.Cut
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {M S A : Finset (Sym2 V)}
    {G : SimpleGraph V} {e f : Sym2 V} {u v : V}

/-- The edges from a specified pair to the unmatched vertices. -/
def boundary (S M : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact S.filter fun f => (∃ u ∈ f, u ∈ e) ∧ (∃ v ∈ f, v ∉ endpoints M)

lemma mem_boundary : f ∈ boundary S M e ↔ f ∈ S ∧
    (∃ u ∈ f, u ∈ e) ∧ (∃ v ∈ f, v ∉ endpoints M) := mem_filter

lemma endpoint_mem (he : e ∈ M) (hu : u ∈ e) : u ∈ endpoints M :=
  mem_biUnion.mpr ⟨e, he, mem_toFinset.mpr hu⟩

lemma boundary_disjoint (S M : Finset (Sym2 V)) (e : Sym2 V) :
    Disjoint M (boundary S M e) := by
  refine disjoint_left.mpr ?_
  intro f hf hb
  obtain ⟨v,hv,hn⟩ := (mem_filter.mp hb).2.2
  exact hn (endpoint_mem hf hv)

private def index (M : Finset (Sym2 V)) (e : Sym2 V) (v : V) :=
  if v ∈ endpoints M then rep M v else e.out.1

private def direct (M : Finset (Sym2 V)) (e : Sym2 V) (v : V) : Prop :=
  v ∈ endpoints M ∧ (v ∈ e ∨ rep M v = v)

private def paint (M : Finset (Sym2 V)) (e : Sym2 V) (x : V → Bool) (v : V) : Bool := by
  classical
  exact if direct M e v then x (index M e v) else !x (index M e v)

private lemma paint_at (h : Matching M) (he : e ∈ M) (hu : u ∈ e) (x : V → Bool) :
    paint M e x u = x e.out.1 := by
  have hu' := endpoint_mem he hu
  simp [paint, direct, index, hu', hu, h.rep_of_mem he hu]

private lemma paint_out (hn : u ∉ endpoints M) (e : Sym2 V) (x : V → Bool) :
    paint M e x u = !x e.out.1 := by simp [paint, direct, index, hn]

private lemma paint_other (h : Matching M) (he : e ∈ M) (hf : f ∈ M) (hne : f ≠ e)
    (hv : v ∈ f) (x : V → Bool) : paint M e x v = twist M x v := by
  have hn : v ∉ e := fun hv' => hne (h.unique hf he hv hv')
  simp [paint, direct, index, endpoint_mem hf hv, hn, twist]

private lemma paint_matched (h : Matching M) (he : e ∈ M) (hf : f ∈ M)
    (hne : f ≠ e) (hg : f ∈ G.edgeSet) (x : V → Bool) :
    same (paint M e x) f = false := by
  have ht := h.crosses hf hg x
  induction f using Sym2.ind with | h u v =>
  rw [same_mk, paint_other h he hf hne (show u ∈ s(u,v) by simp),
    paint_other h he hf hne (show v ∈ s(u,v) by simp)]
  exact ht

private lemma paint_boundary (h : Matching M) (he : e ∈ M) (hf : f ∈ boundary S M e)
    (x : V → Bool) : same (paint M e x) f = false := by
  obtain ⟨⟨u,hu,hue⟩,v,hv,hvn⟩ := (mem_filter.mp hf).2
  have hne : u ≠ v := fun heq => hvn (heq ▸ endpoint_mem he hue)
  have hpair : f = s(u,v) := by
    induction f using Sym2.ind with | h a b =>
    rw [Sym2.mem_iff] at hu hv
    rw [Sym2.eq_iff]
    grind
  rw [hpair, same_mk, paint_at h he hue, paint_out hvn]
  simp

private lemma index_ne_aux (h : Matching M) (he : e ∈ M) (hne : u ≠ v)
    (hs : s(u,v) ∈ S) (hm : s(u,v) ∉ M) (hb : s(u,v) ∉ boundary S M e)
    (hu : u ∈ endpoints M) : index M e u ≠ index M e v := by
  by_cases hv : v ∈ endpoints M
  · simpa [index, hu, hv] using h.reps_ne hne hm
  · simp only [index, ite_eq_left hu, ite_eq_right hv]
    intro hrep
    have hue := (h.rep_mem he).mp (show rep M u ∈ e by rw [hrep]; exact e.out_fst_mem)
    exact hb (mem_filter.mpr ⟨hs, ⟨u, by simp, hue⟩, v, by simp, hv⟩)

variable [Fintype V]

private lemma paint_half (M : Finset (Sym2 V)) (e : Sym2 V)
    (hn : index M e u ≠ index M e v) :
    (𝔼 x, if same (paint M e x) s(u,v) = true then (1 : ℚ) else 0) = 1/2 := by
  classical
  have hg : s(index M e u, index M e v) ∈ (⊤ : SimpleGraph V).edgeSet :=
    (SimpleGraph.top_adj _ _).mpr hn
  have hb (a b : Bool) : ((!a) == b) = true ↔ (a == b) = false := by
    cases a <;> cases b <;> decide
  have hb' (a b : Bool) : (a == (!b)) = true ↔ (a == b) = false := by
    cases a <;> cases b <;> decide
  have hc (a b : Bool) : ((!a) == (!b)) = (a == b) := by cases a <;> cases b <;> decide
  let b := decide (direct M e u ↔ direct M e v)
  refine Eq.trans (expect_congr rfl ?_) (edge_half hg b)
  intro x _
  have hi : same (paint M e x) s(u,v) = true ↔ same x s(index M e u, index M e v) = b := by
    by_cases hu : direct M e u <;> by_cases hv : direct M e v <;>
      simp only [paint, same_mk, hu, hv, b, ite_true, ite_false, hc, hb, hb'] <;>
      simp
  by_cases hx : same (paint M e x) s(u,v) = true
  · rw [ite_eq_left hx, ite_eq_left (hi.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hi.mpr hx)]

/-- For each free edge, the matched edge contributes at most one, the
other forced edges contribute zero and every remaining edge contributes half. -/
private lemma paint_cost (h : Matching M) (he : e ∈ M) (hf : f ∈ S)
    (hg : f ∈ G.edgeSet) (hmeet : ∃ v ∈ endpoints M, v ∈ f) :
    2 * (𝔼 x, if same (paint M e x) f = true then (1 : ℚ) else 0) +
      (if f ∈ M then 1 else 0) + (if f ∈ boundary S M e then 1 else 0) ≤
      1 + (if f = e then 2 else 0) := by
  by_cases hfm : f ∈ M
  · have hnb := disjoint_left.mp (boundary_disjoint S M e) hfm
    by_cases hfe : f = e
    · have hx : (𝔼 x, if same (paint M e x) f = true then (1 : ℚ) else 0) ≤ 1 :=
        expect_le univ_nonempty fun x _ => by split <;> norm_num
      rw [ite_eq_left hfm, ite_eq_right hnb, ite_eq_left hfe]
      linarith
    · norm_num [hfm, hnb, hfe, paint_matched h he hfm hfe hg]
  have hfe : f ≠ e := fun heq => hfm (heq.symm ▸ he)
  by_cases hb : f ∈ boundary S M e
  · norm_num [hfm, hfe, hb, paint_boundary h he hb]
  rw [ite_eq_right hfm, ite_eq_right hb, ite_eq_right hfe]
  induction f using Sym2.ind with | h u v =>
  have hne := (show G.Adj u v from hg).ne
  have hi : index M e u ≠ index M e v := by
    obtain ⟨w,hw,hwf⟩ := hmeet
    rcases Sym2.mem_iff.mp hwf with rfl | rfl
    · exact index_ne_aux h he hne hf hfm hb hw
    · rw [Sym2.eq_swap] at hf hfm hb
      exact (index_ne_aux h he hne.symm hf hfm hb hw).symm
  rw [paint_half M e hi]
  norm_num

/-- A fixed set of edges together with all noncrossing edges in a
disjoint free set. The free set contains only genuine graph edges. -/
structure SimplePlan (G : SimpleGraph V) (A S : Finset (Sym2 V)) : Prop where
  edges : (S : Set (Sym2 V)) ⊆ G.edgeSet
  disjoint : Disjoint S A
  triangles : ∀ T ∈ Tuza.triangles G, ¬Disjoint T A ∨ T ⊆ S

lemma SimplePlan.lower (h : SimplePlan G A S) (x : V → Bool) :
    coveringNumber G ≤ A.card + (S.filter fun f => same x f = true).card := by
  have hc : IsCover (Tuza.triangles G) (A ∪ S.filter fun f => same x f = true) := by
    intro T ht
    rcases h.triangles T ht with ha|hs
    · obtain ⟨e, he, hea⟩ := not_disjoint_iff.mp ha
      exact ⟨e,he,mem_union_left _ hea⟩
    · obtain ⟨e, he, he'⟩ := noncrossing ht x
      exact ⟨e,he,mem_union_right _ (mem_filter.mpr ⟨hs he,he'⟩)⟩
  exact hc.tau_le.trans (card_union_le _ _)

lemma SimplePlan.pair_cost (h : SimplePlan G A S) (hM : Matching M) (hm : M ⊆ S) :
    2 * coveringNumber G + M.card ≤ 2 * A.card + S.card := by
  have hp : Pattern G (S ∪ A) A ∅ ∅ := by
    intro T ht
    exact (h.triangles T ht).imp_right fun hs => .inl (hs.trans subset_union_left)
  have hu : M ⊆ (S ∪ A) \ A := fun _ he =>
    mem_sdiff.mpr ⟨mem_union_left _ (hm he), disjoint_left.mp h.disjoint (hm he)⟩
  have hb := hM.bound hp subset_union_right hu (by simp)
  rw [card_union_of_disjoint h.disjoint, card_empty] at hb
  omega

lemma SimplePlan.pair_boundary (h : SimplePlan G A S) (hM : Matching M) (hm : M ⊆ S)
    (hmax : ∀ e ∈ S, ∃ v ∈ endpoints M, v ∈ e) (he : e ∈ M) :
    2 * coveringNumber G + M.card + (boundary S M e).card ≤ 2 * A.card + S.card + 2 := by
  have hsum := sum_le_sum (s := S) (fun f hf => paint_cost hM he hf (h.edges hf) (hmax f hf))
  have hb : boundary S M e ⊆ S := fun _ hf => (mem_boundary.mp hf).1
  simp only [sum_add_distrib, ← mul_sum, ← expect_sum_comm, sum_boole,
    filter_mem_eq_inter, inter_eq_right.mpr hm, inter_eq_right.mpr hb, sum_const,
    nsmul_eq_mul, mul_one, sum_ite_eq', hm he, ite_true] at hsum
  have hmean : (coveringNumber G : ℚ) ≤ 𝔼 x, ((A.card : ℚ) +
      ((S.filter fun f => same (paint M e x) f = true).card : ℚ)) := by
    apply le_expect univ_nonempty
    exact fun x _ => by exact_mod_cast h.lower (paint M e x)
  rw [expect_add_distrib, Fintype.expect_const] at hmean
  have hq : 2 * (coveringNumber G : ℚ) + M.card + (boundary S M e).card ≤
      2 * (A.card : ℚ) + S.card + 2 := by linarith only [hsum, hmean]
  exact_mod_cast hq

/-- Count the free edges. Edges on the matched vertices cost at most
`(2m choose 2)`. Every other edge is in the boundary of a matched pair. -/
lemma SimplePlan.count (h : SimplePlan G A S) {d : ℕ}
    (hd : 2 * A.card + S.card ≤ 2 * coveringNumber G + d) :
    ∃ m ≤ d, 2 * coveringNumber G + m ≤ 2 * A.card + S.card ∧
      S.card ≤ m^2 + m*d + m := by
  obtain ⟨M, hm, hM, hmax⟩ := maximal_matching S
  have hp := h.pair_cost hM hm
  have hle : M.card ≤ d := by omega
  refine ⟨M.card, hle, hp, ?_⟩
  let X := endpoints M
  have hs : S ⊆ X.offDiag.image Sym2.mk.uncurry ∪ M.biUnion (boundary S M) := by
    intro f hf
    by_cases hall : ∀ v ∈ f, v ∈ X
    · apply mem_union_left
      induction f using Sym2.ind with | h a b =>
      exact mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨hall a (by simp), hall b (by simp),
        (show G.Adj a b from h.edges hf).ne⟩,rfl⟩
    · apply mem_union_right
      obtain ⟨u,hu,huf⟩ := hmax f hf
      obtain ⟨e, he, hue⟩ := mem_biUnion.mp hu
      push Not at hall
      exact mem_biUnion.mpr ⟨e,he,mem_boundary.mpr ⟨hf,⟨u,huf,mem_toFinset.mp hue⟩,hall⟩⟩
  have hbound : (M.biUnion (boundary S M)).card ≤ M.card * (d + 2 - M.card) := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _e ∈ M, (d + 2 - M.card) := by
        apply sum_le_sum
        intro e he
        have := h.pair_boundary hM hm hmax he
        omega
      _ = _ := by simp
  have htop := (card_le_card hs).trans (card_union_le _ _)
  rw [Sym2.card_image_offDiag] at htop
  have hc := htop.trans (Nat.add_le_add (Nat.choose_le_choose 2 (endpoints_card M)) hbound)
  have hchoose : (2 * M.card).choose 2 + M.card = 2 * M.card^2 := by
    rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, mul_one,
      show 2 * M.card * (2 * M.card) = 4 * M.card^2 by ring]
    have : M.card ≤ M.card^2 := by nlinarith [Nat.zero_le M.card]
    omega
  have hd' : M.card * (d + 2 - M.card) + M.card^2 = M.card * d + 2 * M.card := by
    rw [sq, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    ring
  omega

end
end Tuza.Cut
