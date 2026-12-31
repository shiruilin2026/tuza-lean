import Tuza.Savings

/-!
# Improving the basic cut by forcing a matching to cross

Select a maximal matching among edges that cost nothing on crossing.
Give its endpoints opposite bits, using one independent fair bit per
matched pair. Every other edge still crosses with probability one half.
The endpoints of the matching meet every eligible edge, relating its
size to the support radius.
-/

namespace Tuza
open Finset Sym2
open scoped BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V] {M O A L R : Finset (Sym2 V)}
  {G : SimpleGraph V} {e f : Sym2 V} {u v : V}

namespace Cut

def Matching (M : Finset (Sym2 V)) : Prop :=
  (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset

def endpoints (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset

lemma endpoints_card (M : Finset (Sym2 V)) : (endpoints M).card ≤ 2 * M.card := by
  calc
    _ ≤ ∑ e ∈ M, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

lemma maximal_matching (S : Finset (Sym2 V)) :
    ∃ M ⊆ S, Matching M ∧ ∀ e ∈ S, ∃ v ∈ endpoints M, v ∈ e := by
  classical
  let T := S.powerset.filter Matching
  have ht : T.Nonempty := ⟨∅, by simp [T, Matching]⟩
  obtain ⟨M,hm,hmax⟩ := exists_max_image T card ht
  obtain ⟨hsub, hM⟩ := mem_filter.mp hm
  have hs := mem_powerset.mp hsub
  refine ⟨M, hs, hM, ?_⟩
  intro e he
  by_contra! hn
  have hd (f : Sym2 V) (hf : f ∈ M) : Disjoint e.toFinset f.toFinset := by
    apply disjoint_left.mpr
    intro v hv hv'
    exact hn v (mem_biUnion.mpr ⟨f,hf,hv'⟩) (mem_toFinset.mp hv)
  have hem : e ∉ M := fun h => disjoint_left.mp (hd e h)
    (mem_toFinset.mpr e.out_fst_mem) (mem_toFinset.mpr e.out_fst_mem)
  have h' : Matching (insert e M) := by
    rw [Matching, coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hM, fun f hf _ => hd f hf⟩
  have hc := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hs), h'⟩)
  rw [card_insert_of_notMem hem] at hc
  omega

/-- Each matched pair uses its first endpoint as representative. -/
def rep (M : Finset (Sym2 V)) (v : V) : V := by
  classical
  exact if h : ∃ e ∈ M, v ∈ e then h.choose.out.1 else v

lemma Matching.unique (h : Matching M) (he : e ∈ M) (hf : f ∈ M) (hu : u ∈ e) (hv : u ∈ f) :
    e = f :=
  by_contra fun hne => disjoint_left.mp (h he hf hne) (mem_toFinset.mpr hu) (mem_toFinset.mpr hv)

lemma Matching.rep_of_mem (h : Matching M) (he : e ∈ M) (hu : u ∈ e) :
    rep M u = e.out.1 := by
  classical
  have hex : ∃ f ∈ M, u ∈ f := ⟨e,he,hu⟩
  rw [rep, dite_eq_left hex, h.unique hex.choose_spec.1 he hex.choose_spec.2 hu]

lemma Matching.rep_mem (h : Matching M) (he : e ∈ M) : rep M u ∈ e ↔ u ∈ e := by
  classical
  by_cases hex : ∃ f ∈ M, u ∈ f
  · obtain ⟨f, hf, hu⟩ := hex
    constructor
    · intro hr
      rw [h.rep_of_mem hf hu] at hr
      exact h.unique hf he f.out_fst_mem hr ▸ hu
    · intro hu
      rw [h.rep_of_mem he hu]
      exact e.out_fst_mem
  · simp [rep, hex]

lemma Matching.reps_ne (h : Matching M) (hne : u ≠ v) (he : s(u,v) ∉ M) :
    rep M u ≠ rep M v := by
  classical
  intro hr
  have hnot (e : Sym2 V) (hem : e ∈ M) (hu : u ∈ e) (hv : v ∈ e) : False := by
    apply he
    have hpair : s(u,v) = e := by
      induction e using Sym2.ind with | h a b =>
      rw [Sym2.mem_iff] at hu hv
      rw [Sym2.eq_iff]
      grind
    exact hpair.symm ▸ hem
  have h₁ : ¬∃ e ∈ M, u ∈ e := by
    rintro ⟨e, hem, hu⟩
    exact hnot e hem hu ((h.rep_mem hem).mp (hr ▸ (h.rep_mem hem).mpr hu))
  have h₂ : ¬∃ e ∈ M, v ∈ e := by
    rintro ⟨e, hem, hv⟩
    exact hnot e hem ((h.rep_mem hem).mp (hr.symm ▸ (h.rep_mem hem).mpr hv)) hv
  exact hne (by simpa [rep, h₁, h₂] using hr)

/-- On a matched edge the second endpoint uses the opposite bit. -/
def twist (M : Finset (Sym2 V)) (x : V → Bool) (v : V) : Bool :=
  if rep M v = v then x (rep M v) else !x (rep M v)

lemma Matching.crosses (h : Matching M) (he : e ∈ M) (hg : e ∈ G.edgeSet) (x : V → Bool) :
    same (twist M x) e = false := by
  induction e using Sym2.ind with | h u v =>
  have hne := (show G.Adj u v from hg).ne
  have hu := h.rep_of_mem he (show u ∈ s(u,v) by simp)
  have hv := h.rep_of_mem he (show v ∈ s(u,v) by simp)
  rcases Sym2.mem_iff.mp (s(u,v)).out_fst_mem with heq|heq
  · rw [heq] at hu hv
    simp [twist, hu, hv, hne]
  · rw [heq] at hu hv
    simp [twist, hu, hv, hne.symm]

variable [Fintype V]

lemma Matching.half (h : Matching M) (he : e ∉ M) (hg : e ∈ G.edgeSet) (b : Bool) :
    (𝔼 x : V → Bool, if same (twist M x) e = b then (1 : ℚ) else 0) = 1 / 2 := by
  induction e using Sym2.ind with | h u v =>
  have hr := h.reps_ne (show G.Adj u v from hg).ne he
  have htop : s(rep M u, rep M v) ∈ (⊤ : SimpleGraph V).edgeSet :=
    (SimpleGraph.top_adj _ _).mpr hr
  have hb (p q c : Bool) : ((!p) == q) = c ↔ (p == q) = !c := by
    cases p <;> cases q <;> cases c <;> decide
  have hb' (p q c : Bool) : (p == (!q)) = c ↔ (p == q) = !c := by
    cases p <;> cases q <;> cases c <;> decide
  have hc (p q : Bool) : ((!p) == (!q)) = (p == q) := by cases p <;> cases q <;> decide
  by_cases hu : rep M u = u <;> by_cases hv : rep M v = v
  · simpa [twist, hu, hv] using edge_half htop b
  · simpa [twist, hu, hv, hb'] using edge_half htop (!b)
  · simpa [twist, hu, hv, hb] using edge_half htop (!b)
  · refine Eq.trans (expect_congr rfl ?_) (edge_half htop b)
    intro x _
    by_cases hex : (x (rep M u) == x (rep M v)) = b <;>
      simp [twist, hu, hv, hc, hex]

lemma Matching.select_mean (h : Matching M) (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (b : Bool) (hb : b = true ∨ Disjoint S M) :
    (𝔼 x, ((select G (twist M x) S b).card : ℚ)) ≤ ((S \ M).card : ℚ) / 2 := by
  have he (x : V → Bool) : select G (twist M x) S b = select G (twist M x) (S \ M) b := by
    ext e
    simp only [select, mem_filter, mem_prune, mem_sdiff]
    refine ⟨fun hn => ⟨⟨⟨hn.1.1, ?_⟩, hn.1.2⟩, hn.2⟩, fun hn => ⟨⟨hn.1.1.1,hn.1.2⟩,hn.2⟩⟩
    intro hm
    rcases hb with rfl | hd
    · exact Bool.false_ne_true ((h.crosses hm hn.1.2 x).symm.trans hn.2)
    · exact disjoint_left.mp hd hn.1.1 hm
  simp only [he]
  simp only [select, ← sum_boole, expect_sum_comm]
  rw [sum_congr rfl (fun e he => h.half (mem_sdiff.mp (mem_prune.mp he).1).2
    (mem_prune.mp he).2 b)]
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (prune_card G _)) (by norm_num)

/-- Forcing the matching saves half an edge per matched pair. -/
theorem Matching.bound (h : Matching M) (hpat : Pattern G O A L R) (ha : A ⊆ O)
    (hm : M ⊆ O \ A) (hl : Disjoint L M) :
    2 * coveringNumber G + M.card ≤ O.card + A.card + L.card + R.card := by
  have hpoint (x : V → Bool) : (coveringNumber G : ℚ) ≤
      (prune G A).card + ((select G (twist M x) (O \ A) true).card : ℚ) +
        (select G (twist M x) L false).card + (select G (twist M x) R true).card := by
    have ht := (covers hpat (twist M x)).tau_le
    unfold purchase at ht
    exact_mod_cast ht.trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hmean := le_expect univ_nonempty fun x _ => hpoint x
  simp only [expect_add_distrib, Fintype.expect_const] at hmean
  have ho := h.select_mean G (O \ A) true (.inl rfl)
  have hl' := h.select_mean G L false (.inr hl)
  have hr := h.select_mean G R true (.inl rfl)
  have hp : ((prune G A).card : ℚ) ≤ A.card := Nat.cast_le.mpr (prune_card _ _)
  have h1 : ((O \ A).card : ℚ) + A.card = O.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ha
  have h2 : (((O \ A) \ M).card : ℚ) + M.card = (O \ A).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hm
  have h3 : ((L \ M).card : ℚ) ≤ L.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have h4 : ((R \ M).card : ℚ) ≤ R.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have : 2 * (coveringNumber G : ℚ) + M.card ≤ (O.card : ℚ) + A.card + L.card + R.card :=
    by linarith only [hmean, ho, hl', hr, hp, h1, h2, h3, h4]
  exact_mod_cast this

end Cut

variable [Fintype V] {F : GroupFamily (Sym2 V)}

/-- At least `6n+a−5p ≥ n` support edges cost nothing on crossing.
The endpoints of a maximal matching meet them all. -/
theorem IsOptimal.matching_witness (h : IsOptimal (triangles G) F) (hn : 0 < packingNumber G) :
    ∃ M : Finset (Sym2 V), Cut.Matching M ∧
      2 * coveringNumber G + M.card ≤ 5 * F.card + (books F).card ∧
      6 * packingNumber G + (books F).card ≤
        (incidentSupport F (Cut.endpoints M)).card + 5 * F.card ∧
      supportRadius G F ≤ 2 * M.card := by
    obtain ⟨A,L,R,hpat,hsub,hc⟩ := h.basic_lists hn
    let S := (occupied F \ A) \ L
    obtain ⟨M, hm, hM, hmax⟩ := Cut.maximal_matching S
    have hm' : M ⊆ extended G F \ A := by
      intro e he
      obtain ⟨heo, ha⟩ := mem_sdiff.mp (mem_sdiff.mp (hm he)).1
      exact mem_sdiff.mpr ⟨mem_union_left _ heo, ha⟩
    have hl : Disjoint L M := disjoint_left.mpr fun _ he hmem => (mem_sdiff.mp (hm hmem)).2 he
    have hcut := hM.bound hpat hsub hm' hl
    have hsize : 6 * packingNumber G + (books F).card ≤ S.card + 5 * F.card := by
      have ho : occupied F ⊆ extended G F := subset_union_left
      have := card_le_card ho
      have := h.support_size
      have := card_le_card_sdiff_add_card (s := occupied F) (t := A)
      have := card_le_card_sdiff_add_card (s := occupied F \ A) (t := L)
      unfold S
      omega
    have hs : S ⊆ incidentSupport F (Cut.endpoints M) := by
      intro e he
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp he).1).1, hmax e he⟩
    have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
    have hs' := card_le_card hs
    refine ⟨M, hM, by omega, by omega, ?_⟩
    exact (supportRadius_le (X := Cut.endpoints M) (by omega)).trans (Cut.endpoints_card M)

theorem IsOptimal.matching_cut (h : IsOptimal (triangles G) F) :
    4 * coveringNumber G + supportRadius G F ≤ 10 * F.card + 2 * (books F).card := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨M, _, hc, _, hr⟩ := h.matching_witness hn
    omega
  · have hr : supportRadius G F ≤ 0 := supportRadius_le (X := ∅) (by omega)
    have := h.basic_cut
    omega

/-- An integer support-radius improvement to the preliminary bound. -/
theorem IsOptimal.bound27_radius (h : IsOptimal (triangles G) F) :
    40 * coveringNumber G + 7 * supportRadius G F ≤ 108 * packingNumber G := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have ha : (books F).card ≤ F.card := card_filter_le _ _
  have := h.matching_cut
  have := h.deterministic_nine
  have := h.feasible.supplement_card
  omega

variable [DecidableRel G.Adj]

private theorem matching_numbers (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ m : ℕ, 20 * coveringNumber G + 7 * m ≤ 54 * packingNumber G ∧
      packingNumber G ≤ 2 * m * G.maxDegree ∧
      32 * coveringNumber G + 11 * m ≤ 84 * packingNumber G + 2 * m * G.maxDegree := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨F, h⟩ := exists_optimal (triangles G)
    obtain ⟨M, _, hc, hs, _⟩ := h.matching_witness hn
    have hi := (h.feasible.incidentSupport_le (Cut.endpoints M)).trans
      (Nat.mul_le_mul_right G.maxDegree (Cut.endpoints_card M))
    have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
    have ha : (books F).card ≤ F.card := card_filter_le _ _
    have := h.deterministic_nine
    have := h.feasible.supplement_card
    exact ⟨M.card, by omega, by omega, by omega⟩
  · have := (elementary_bounds G).2
    exact ⟨0, by omega, by simp; omega, by simp; omega⟩

/-- Equivalently, for positive maximum degree the packing coefficient
is at most `27/10 − 7/(40 Δ)`. -/
theorem bound27_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    40 * G.maxDegree * coveringNumber G + 7 * packingNumber G ≤
      108 * G.maxDegree * packingNumber G := by
  obtain ⟨m, h, h', _⟩ := matching_numbers G
  linarith only [Nat.mul_le_mul_left (2 * G.maxDegree) h, h']

/-- For maximum degree at least six, retain the full count of free
crossing edges. This gives the sharper ratio `(108 Δ − 6)/(40 Δ + 4)`. -/
theorem bound27_maxDegree_six (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 6 ≤ G.maxDegree) :
    (40 * G.maxDegree + 4) * coveringNumber G + 6 * packingNumber G ≤
      108 * G.maxDegree * packingNumber G := by
  obtain ⟨m, h, _, h'⟩ := matching_numbers G
  have hde : 2 * G.maxDegree - 11 + 11 = 2 * G.maxDegree := by omega
  have hh := Nat.mul_le_mul_left (2 * G.maxDegree - 11) h
  linarith only [hh, h', congrArg (fun k => k * coveringNumber G) hde,
    congrArg (fun k => k * packingNumber G) hde, congrArg (fun k => k * m) hde]

end
end Tuza
