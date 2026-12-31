import Tuza.Core

/-!
# A deterministic cover with a nine-edge allowance per unit of deficit

The unconditional estimate uses three triangle edges and at most six
opposite spokes per selected triangle. The six-edge recursion is proved
separately under the explicit local hypothesis `ResidualDichotomy`.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E]
variable {H P Q : Finset (Finset E)} {F : GroupFamily E} {g : PageGroup E}
  {t u : Finset E}

theorem IsFeasible.two_outside_core (h : IsFeasible H F) (h3 : TripleSystem H)
    (hg : g ∈ F) (hu : u ∈ g) : (u \ core F).card ≤ 2 := by
  have hc := (h.valid g hg).fixed_card h3
  obtain ⟨e, he⟩ := card_pos.mp (by split at hc <;> omega : 0 < (fixedEdges g).card)
  have heu : e ∈ u := (mem_filter.mp he).2 u hu
  have hec : e ∈ core F := mem_biUnion.mpr ⟨g, hg, he⟩
  have hs : u \ core F ⊆ u.erase e := by
    intro a ha
    obtain ⟨hm, hn⟩ := mem_sdiff.mp ha
    exact mem_erase.mpr ⟨fun heq => hn (heq ▸ hec), hm⟩
  apply (card_le_card hs).trans
  rw [card_erase_of_mem heu, h3 u ((h.valid g hg).subset hu)]

/-- Every group can retain a page disjoint from the indicated set of edges. -/
def Avoidable (F : GroupFamily E) (S : Finset E) : Prop :=
  ∀ g ∈ F, ∃ u ∈ g, Disjoint S u

theorem IsPacking.combine (hP : IsPacking H P) (hQ : IsPacking H Q)
    (hd : ∀ u ∈ Q, Disjoint (P.biUnion id) u) : IsPacking H (Q ∪ P) := by
  refine ⟨union_subset hQ.1 hP.1, ?_⟩
  rw [coe_union, Set.pairwise_union_of_symm]
  exact ⟨hQ.2, hP.2, fun u hu t ht _ =>
    ((disjoint_biUnion_left _ _ _).mp (hd u hu) t ht).symm⟩

/-- Keeping one avoiding page per group extends the packing. -/
theorem IsFeasible.deficit_bound (h : IsFeasible H F) (h3 : TripleSystem H)
    (hp : IsPacking H P) (hav : Avoidable F (P.biUnion id)) :
    P.card ≤ nu H - F.card := by
  obtain ⟨Q, hQ, hc, hd⟩ := h.select_pages h3 (Disjoint (P.biUnion id)) hav
  have hle := (hp.combine hQ (fun u hu => (hd u hu).1)).card_le
  have hd' : Disjoint Q P := by
    refine disjoint_left.mpr fun u hu h' => ?_
    obtain ⟨e, he⟩ := h3.ne (hQ.1 hu)
    exact disjoint_left.mp (hd u hu).1 (mem_biUnion.mpr ⟨u, h', he⟩) he
  rw [card_union_of_disjoint hd', hc] at hle
  omega

private theorem maximal_avoidable (h : IsFeasible H F) :
    ∃ P, IsPacking H P ∧ Avoidable F (P.biUnion id) ∧
      ∀ Q, IsPacking H Q → Avoidable F (Q.biUnion id) → Q.card ≤ P.card := by
  classical
  let S := H.powerset.filter fun P => IsPacking H P ∧ Avoidable F (P.biUnion id)
  have hs (P) : P ∈ S ↔ IsPacking H P ∧ Avoidable F (P.biUnion id) := by
    simp only [S, mem_filter, mem_powerset]
    exact ⟨And.right, fun hm => ⟨hm.1.1, hm⟩⟩
  have he : ∅ ∈ S := by
    refine (hs _).mpr ⟨empty_packing H, fun g hg => ?_⟩
    obtain ⟨u, hu⟩ := (h.valid g hg).nonempty
    exact ⟨u, hu, by simp⟩
  obtain ⟨P, hp, hm⟩ := S.exists_max_image card ⟨∅, he⟩
  exact ⟨P, ((hs P).mp hp).1, ((hs P).mp hp).2,
    fun Q hQ ha => hm Q ((hs Q).mpr ⟨hQ, ha⟩)⟩

/-- A maximal packing compatible with the retained pages leaves a cover
consisting of its own edges and at most two spokes from each touched group. -/
theorem IsFeasible.residual_nine (h : IsFeasible H F) (h3 : TripleSystem H) :
    ∃ C : Finset E, C.card ≤ 9 * (nu H - F.card) ∧
      ∀ t ∈ H, Avoidable F t → ∃ e ∈ t, e ∈ core F ∪ C := by
  obtain ⟨P, hp, hav, hmax⟩ := maximal_avoidable h
  let S := P.biUnion id
  let R := touched F S
  let f (g : PageGroup E) := if hg : g ∈ F then (hav g hg).choose else ∅
  have hf (g) (hg : g ∈ F) : f g ∈ g ∧ Disjoint S (f g) := by
    simpa [f, hg, S] using (hav g hg).choose_spec
  let D := R.biUnion fun g => f g \ core F
  have hS : S.card = 3 * P.card := hp.card_union h3
  have hR : R.card ≤ 3 * P.card :=
    (h.card_touched S).trans ((card_le_card inter_subset_left).trans hS.le)
  have hD : D.card ≤ 2 * R.card := by
    calc
      _ ≤ ∑ g ∈ R, (f g \ core F).card := card_biUnion_le
      _ ≤ ∑ _ ∈ R, 2 := by
        refine sum_le_sum fun g hg => ?_
        have hm := (mem_filter.mp hg).1
        exact h.two_outside_core h3 hm (hf g hm).1
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨S ∪ D, ?_, ?_⟩
  · have := h.deficit_bound h3 hp hav
    have := card_union_le S D
    omega
  · intro t ht hat
    rw [← not_disjoint_iff]
    intro hd
    obtain ⟨hcore, hsd⟩ := disjoint_union_right.mp hd
    obtain ⟨htS, htD⟩ := disjoint_union_right.mp hsd
    have htP (u) (hu : u ∈ P) := (disjoint_biUnion_right _ _ _).mp htS u hu
    have hn : t ∉ P := by
      intro ht'
      obtain ⟨e, he⟩ := h3.ne ht
      exact disjoint_left.mp (htP t ht') he he
    have hnew : Avoidable F ((insert t P).biUnion id) := by
      rw [biUnion_insert]
      intro g hg
      by_cases hr : g ∈ R
      · refine ⟨f g, (hf _ hg).1, disjoint_union_left.mpr ⟨?_, (hf _ hg).2⟩⟩
        refine disjoint_left.mpr fun e he he' => ?_
        exact disjoint_left.mp htD he
          (mem_biUnion.mpr ⟨g, hr, mem_sdiff.mpr ⟨he', disjoint_left.mp hcore he⟩⟩)
      · obtain ⟨u, hu, hd⟩ := hat g hg
        have ha : Disjoint S (support g) :=
          by_contra fun hh => hr (mem_filter.mpr ⟨hg, hh⟩)
        exact ⟨u, hu, disjoint_union_left.mpr ⟨hd, ha.mono_right (subset_support hu)⟩⟩
    have := hmax _ (hp.insert ht htP) hnew
    rw [card_insert_of_notMem hn] at this
    omega

variable {R A B : GroupFamily E}

theorem Avoidable.disjoint_core (ha : Avoidable F t) : Disjoint t (core F) := by
  refine (disjoint_biUnion_right _ _ _).mpr fun g hg => ?_
  obtain ⟨u, hu, hd⟩ := ha g hg
  exact hd.mono_right (show fixedEdges g ⊆ u from fun _ he => (mem_filter.mp he).2 u hu)

theorem occupied_mono (hs : A ⊆ R) : occupied A ⊆ occupied R := by
  exact biUnion_subset_iff_forall_subset.mpr fun _ hg => support_subset_occupied (hs hg)

theorem subset_occupied_touched (ht : t ⊆ occupied R) : t ⊆ occupied (touched R t) := by
  intro e he
  obtain ⟨g, hg, he'⟩ := mem_biUnion.mp (ht he)
  exact mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨hg, not_disjoint_iff.mpr ⟨e, he, he'⟩⟩, he'⟩

/-- The residual triangles supported on the designated books. They avoid the
core and can leave a page unused in every group. -/
noncomputable def residual (H : Finset (Finset E)) (F R : GroupFamily E) :
    Finset (Finset E) := by
  classical
  exact H.filter fun t => Avoidable F t ∧ t ⊆ occupied R

theorem mem_residual : t ∈ residual H F R ↔ t ∈ H ∧ Avoidable F t ∧ t ⊆ occupied R := by
  classical
  simp [residual]

theorem IsFeasible.tau_residual_nine (h : IsFeasible H F) (h3 : TripleSystem H)
    (R : GroupFamily E) : tau (residual H F R) ≤ 9 * (nu H - F.card) := by
  obtain ⟨C, hc, hcov⟩ := h.residual_nine h3
  have hC : IsCover (residual H F R) C := by
    intro t ht
    obtain ⟨hm, ha, _⟩ := mem_residual.mp ht
    obtain ⟨e, he, he'⟩ := hcov t hm ha
    exact ⟨e, he, (mem_union.mp he').resolve_left (disjoint_left.mp ha.disjoint_core he)⟩
  exact hC.tau_le.trans hc

theorem IsOptimal.avoidable_structure (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ H) (ha : Avoidable F t) :
    (touched F t).card = 3 ∧ touched F t ⊆ books F ∧ t ⊆ occupied (touched F t) := by
  have hlo : 3 ≤ (books (touched F t)).card := h.three_books h3 ht (filter_subset _ _) (disjoint_untouched F t)
    (fun g hg => ha g (mem_filter.mp hg).1)
  have hb : books (touched F t) ⊆ touched F t := filter_subset _ _
  have hhi := h.feasible.card_touched t
  have hcap : (t ∩ occupied F).card ≤ 3 := (card_le_card inter_subset_left).trans (h3 _ ht).le
  have := card_le_card hb
  refine ⟨by omega, ?_, subset_occupied_touched (R := F) ?_⟩
  · have he := eq_of_subset_of_card_le hb (by omega)
    intro g hg
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1, (mem_filter.mp (he.symm ▸ hg :
      g ∈ books (touched F t))).2⟩
  · have he : t ∩ occupied F = t :=
      eq_of_subset_of_card_le inter_subset_left ((h3 _ ht).le.trans (by omega))
    exact he ▸ inter_subset_right

/-- Local cover in the sense of the deterministic-cover theorem. -/
def LocalSix (T : Finset (Finset E)) (R : GroupFamily E) : Prop :=
  ∃ t ∈ T, ∃ C : Finset E, C.card ≤ 6 ∧
    ∀ u ∈ T, ¬Disjoint (touched R u) (touched R t) → ∃ e ∈ u, e ∈ C

/-- The no-local-cover case of the paper, restricted to individual spokes.
Every spoke of every active book occurs in exactly one residual triangle. -/
def UniqueSpokes (T : Finset (Finset E)) (R : GroupFamily E) : Prop :=
  let A := touched R (T.biUnion id)
  ∀ e ∈ occupied A \ core A, ∃! t, t ∈ T ∧ e ∈ t

/-- The unproved local dichotomy needed for the six-edge recursion. -/
def ResidualDichotomy (H : Finset (Finset E)) (F B : GroupFamily E) : Prop :=
  ∀ R ⊆ B, LocalSix (residual H F R) R ∨ UniqueSpokes (residual H F R) R

theorem UniqueSpokes.packing_count (h : IsFeasible H F) (h3 : TripleSystem H)
    (hR : R ⊆ books F) (hu : UniqueSpokes (residual H F R) R) :
    let T := residual H F R
    let A := touched R (T.biUnion id)
    IsPacking H T ∧ 3 * T.card = 4 * A.card ∧ T.biUnion id ⊆ occupied A := by
  intro T A
  have hs : A ⊆ R := filter_subset _ _
  have hAF : A ⊆ F := Subset.trans hs (Subset.trans hR (filter_subset _ _))
  have hA := h.mono hAF
  have hocc : T.biUnion id ⊆ occupied A :=
    subset_occupied_touched (biUnion_subset_iff_forall_subset.mpr fun _ ht =>
      (mem_residual.mp ht).2.2)
  have hsub : T.biUnion id ⊆ occupied A \ core A := by
    intro e he
    refine mem_sdiff.mpr ⟨hocc he, ?_⟩
    obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
    have hc : core A ⊆ core F := biUnion_subset_iff_forall_subset.mpr fun g hg _ hge =>
      mem_biUnion.mpr ⟨g, hAF hg, hge⟩
    exact fun he' => disjoint_left.mp (mem_residual.mp ht).2.1.disjoint_core het (hc he')
  have hp : IsPacking H T := by
    refine ⟨fun _ ht => (mem_residual.mp ht).1, ?_⟩
    intro t ht u hu' hne
    refine disjoint_left.mpr fun e het heu => ?_
    exact hne ((hu e (hsub (mem_biUnion.mpr ⟨t, ht, het⟩))).unique
      ⟨ht, het⟩ ⟨hu', heu⟩)
  have heq : T.biUnion id = occupied A \ core A := by
    refine Subset.antisymm hsub fun e he => ?_
    obtain ⟨t, ⟨ht, het⟩, _⟩ := hu e he
    exact mem_biUnion.mpr ⟨t, ht, het⟩
  have hb : books A = A := filter_eq_self.mpr (fun _ hg => (mem_filter.mp (hR (hs hg))).2)
  have hc : core A ⊆ occupied A := by
    intro e he
    obtain ⟨g, hg, hge⟩ := mem_biUnion.mp he
    exact support_subset_occupied hg (mem_filter.mp hge).1
  have ho := hA.card_occupied h3
  have hk := hA.card_core h3
  rw [hb] at ho hk
  refine ⟨hp, ?_, hocc⟩
  rw [← hp.card_union h3, heq, card_sdiff_of_subset hc]
  omega

theorem IsPacking.paste (hp : IsPacking H P) (hq : IsPacking H Q)
    (h3 : TripleSystem H) (hd : Disjoint (P.biUnion id) (Q.biUnion id)) :
    IsPacking H (P ∪ Q) ∧ (P ∪ Q).card = P.card + Q.card := by
  have hd' : Disjoint P Q := by
    refine disjoint_left.mpr fun u hu hu' => ?_
    obtain ⟨e, he⟩ := h3.ne (hp.1 hu)
    exact disjoint_left.mp hd (mem_biUnion.mpr ⟨u, hu, he⟩) (mem_biUnion.mpr ⟨u, hu', he⟩)
  exact ⟨hq.combine hp ((disjoint_biUnion_right _ _ _).mp hd.symm), card_union_of_disjoint hd'⟩

theorem IsFeasible.pages (h : IsFeasible H F) (h3 : TripleSystem H) :
    ∃ P, IsPacking H P ∧ P.card = F.card ∧ P.biUnion id ⊆ occupied F := by
  obtain ⟨P, hp, hc, hocc⟩ := h.select_pages h3 (fun _ => True) (by
    intro g hg
    obtain ⟨u, hu⟩ := (h.valid g hg).nonempty
    exact ⟨u, hu, trivial⟩)
  exact ⟨P, hp, hc, biUnion_subset_iff_forall_subset.mpr fun _ hu => (hocc _ hu).2⟩

private theorem pack_local (h : IsFeasible H R) (h3 : TripleSystem H)
    (hRF : R ⊆ F) (ht : t ∈ residual H F R) :
    let A := touched R t
    ∃ P, IsPacking H P ∧ P.card = A.card + 1 ∧ P.biUnion id ⊆ occupied A := by
  intro A
  have hs : A ⊆ R := filter_subset _ _
  obtain ⟨htH, ha, htR⟩ := mem_residual.mp ht
  obtain ⟨P, hp, hc, hsel⟩ := (h.mono hs).select_pages h3 (Disjoint t)
    (fun g hg => ha _ (hRF (hs hg)))
  have hn : t ∉ P := by
    intro htp
    obtain ⟨e, he⟩ := h3.ne htH
    exact disjoint_left.mp (hsel _ htp).1 he he
  refine ⟨insert t P, hp.insert htH (fun _ hu => (hsel _ hu).1),
    by rw [card_insert_of_notMem hn, hc], ?_⟩
  rw [biUnion_insert]
  exact union_subset (subset_occupied_touched htR)
    (biUnion_subset_iff_forall_subset.mpr fun _ hu => (hsel _ hu).2)

private theorem one_per_triangle (h3 : TripleSystem H) (hp : IsPacking H P) :
    ∃ C, IsCover P C ∧ C.card ≤ P.card := by
  let f (t : P) := (h3.ne (hp.1 t.property)).choose
  refine ⟨P.attach.image f, ?_, card_image_le.trans card_attach.le⟩
  intro t ht
  exact ⟨f ⟨t, ht⟩, (h3.ne (hp.1 ht)).choose_spec, mem_image_of_mem _ (mem_attach _ _)⟩

private theorem pack_and_cover (h : IsFeasible H F) (h3 : TripleSystem H)
    (hB : B ⊆ books F) (hD : ResidualDichotomy H F B) (hR : R ⊆ B) :
    ∃ P C, IsPacking H P ∧ P.biUnion id ⊆ occupied R ∧ IsCover (residual H F R) C ∧
      C.card + 6 * R.card ≤ 6 * P.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
  have hRB := Subset.trans hR hB
  have hRF : R ⊆ F := Subset.trans hRB (filter_subset _ _)
  have hfeas := h.mono hRF
  rcases hD R hR with ⟨t, ht, C, hC, hloc⟩ | hu
  · let A := touched R t
    have hA : A ⊆ R := filter_subset _ _
    have hne : A.Nonempty := by
      obtain ⟨e, he⟩ := h3.ne (mem_residual.mp ht).1
      obtain ⟨g, hg, _⟩ := mem_biUnion.mp (subset_occupied_touched (mem_residual.mp ht).2.2 he)
      exact ⟨g, hg⟩
    obtain ⟨P, hp, hsize, hpA⟩ := pack_local hfeas h3 hRF ht
    obtain ⟨Q, D, hq, hqR, hcov, hbound⟩ :=
      ih (R \ A) (sdiff_ssubset hA hne) (Subset.trans sdiff_subset hR)
    obtain ⟨hpq, hpqc⟩ := hp.paste hq h3 ((hfeas.disjoint_parts hA).mono hpA hqR)
    refine ⟨P ∪ Q, C ∪ D, hpq, ?_, ?_, ?_⟩
    · rw [union_biUnion]
      exact union_subset (Subset.trans hpA (occupied_mono hA))
        (Subset.trans hqR (occupied_mono sdiff_subset))
    · intro u hum
      by_cases hd : Disjoint (touched R u) A
      · obtain ⟨hu, ha, hus⟩ := mem_residual.mp hum
        have hs : touched R u ⊆ R \ A := fun _ hg =>
          mem_sdiff.mpr ⟨(mem_filter.mp hg).1, disjoint_left.mp hd hg⟩
        obtain ⟨e, he, hed⟩ := hcov u (mem_residual.mpr
          ⟨hu, ha, Subset.trans (subset_occupied_touched hus) (occupied_mono hs)⟩)
        exact ⟨e, he, mem_union_right _ hed⟩
      · obtain ⟨e, he, hec⟩ := hloc u hum hd
        exact ⟨e, he, mem_union_left _ hec⟩
    · have := card_union_le C D
      have := card_sdiff_add_card_eq_card hA
      change P.card = A.card + 1 at hsize
      omega
  · let T := residual H F R
    let A := touched R (T.biUnion id)
    have hA : A ⊆ R := filter_subset _ _
    obtain ⟨hp, hcount, hpA⟩ := hu.packing_count h h3 hRB
    obtain ⟨C, hC, hsize⟩ := one_per_triangle h3 hp
    obtain ⟨Q, hq, hqsize, hqR⟩ := (hfeas.mono (sdiff_subset : R \ A ⊆ R)).pages h3
    obtain ⟨hpq, hpqc⟩ := hp.paste hq h3 ((hfeas.disjoint_parts hA).mono hpA hqR)
    refine ⟨T ∪ Q, C, hpq, ?_, hC, ?_⟩
    · rw [union_biUnion]
      exact union_subset (Subset.trans hpA (occupied_mono hA))
        (Subset.trans hqR (occupied_mono sdiff_subset))
    · have := card_sdiff_add_card_eq_card hA
      change 3 * T.card = 4 * A.card at hcount
      change (T ∪ Q).card = T.card + Q.card at hpqc
      change C.card ≤ T.card at hsize
      omega

/-- The six-edge bound given only the local dichotomy. The induction combines
actual packings supported on disjoint subfamilies, then adds one page for
every group outside the designated set of books. -/
theorem IsFeasible.tau_residual_six (h : IsFeasible H F) (h3 : TripleSystem H)
    (hB : B ⊆ books F) (hD : ResidualDichotomy H F B) :
    tau (residual H F B) ≤ 6 * (nu H - F.card) := by
  have hs : B ⊆ F := Subset.trans hB (filter_subset _ _)
  obtain ⟨P, C, hp, hpB, hcover, hc⟩ := pack_and_cover h h3 hB hD (Subset.refl B)
  obtain ⟨Q, hq, hsize, hqR⟩ := (h.mono (sdiff_subset : F \ B ⊆ F)).pages h3
  obtain ⟨hpq, hpqc⟩ := hp.paste hq h3 ((h.disjoint_parts hs).mono hpB hqR)
  have := hpq.card_le
  have := card_sdiff_add_card_eq_card hs
  exact hcover.tau_le.trans (by omega)

/-! ### The local exchange behind the no-local-cover case -/

/-- Two disjoint avoidable triangles sharing a book cannot both be avoided by
one page in each group. Otherwise inserting both gains six against at most five. -/
theorem IsOptimal.shared_book (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ H) (hat : Avoidable F t) (hu : u ∈ H) (hau : Avoidable F u)
    (htu : Disjoint t u) (hshare : ¬Disjoint (touched F t) (touched F u)) :
    ¬Avoidable F (t ∪ u) := by
  intro ha
  let A := touched F t ∪ touched F u
  have hs : A ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  obtain ⟨htc, _, hto⟩ := h.avoidable_structure h3 ht hat
  obtain ⟨huc, _, huo⟩ := h.avoidable_structure h3 hu hau
  have hcap : A.card ≤ 5 := by
    have hh := card_union_add_card_inter (touched F t) (touched F u)
    obtain ⟨g, hg, hg'⟩ := not_disjoint_iff.mp hshare
    have hn : 0 < (touched F t ∩ touched F u).card :=
      card_pos.mpr ⟨g, mem_inter.mpr ⟨hg, hg'⟩⟩
    unfold A
    omega
  obtain ⟨P, hp, hc, hsel⟩ := (h.feasible.mono hs).select_pages h3 (Disjoint (t ∪ u))
    (fun _ hg => ha _ (hs hg))
  have htp (v) (hv : v ∈ P) : Disjoint t v := (disjoint_union_left.mp (hsel v hv).1).1
  have hup (v) (hv : v ∈ P) : Disjoint u v := (disjoint_union_left.mp (hsel v hv).1).2
  have hnew : IsPacking H (insert t (insert u P)) := by
    refine (hp.insert hu hup).insert ht fun v hv => ?_
    rcases mem_insert.mp hv with rfl | hmem
    · exact htu
    · exact htp _ hmem
  have hno : u ∉ P := by
    intro hm
    obtain ⟨e, he⟩ := h3.ne hu
    exact disjoint_left.mp (hup _ hm) he he
  have hnt : t ∉ insert u P := by
    intro hm
    obtain ⟨e, he⟩ := h3.ne ht
    rcases mem_insert.mp hm with rfl | hm
    · exact disjoint_left.mp htu he he
    · exact disjoint_left.mp (htp _ hm) he he
  have hocc : occupied (allSingles (insert t (insert u P))) ⊆ occupied A := by
    rw [occupied_allSingles, biUnion_insert, biUnion_insert]
    exact union_subset (Subset.trans hto (occupied_mono subset_union_left))
      (union_subset (Subset.trans huo (occupied_mono subset_union_right))
        (biUnion_subset_iff_forall_subset.mpr fun _ hv => (hsel _ hv).2))
  have he := (h.exchange h3 hs hnew.feasible ((h.feasible.disjoint_parts hs).mono_left hocc)).1
  rw [score_allSingles, card_insert_of_notMem hnt, card_insert_of_notMem hno, hc, score] at he
  have hb : (books A).card ≤ A.card := card_filter_le _ _
  omega

theorem touched_mono (hs : R ⊆ F) (t : Finset E) : touched R t ⊆ touched F t := by
  intro g hg
  obtain ⟨hm, hd⟩ := mem_filter.mp hg
  exact mem_filter.mpr ⟨hs hm, hd⟩


/-- On a set of edges meeting as many groups as it has edges, no group
can supply two different edges. -/
theorem IsFeasible.one_per_group (h : IsFeasible H R) (hc : (touched R t).card = t.card)
    (hg : g ∈ R) : (t ∩ support g).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨hat, hag⟩ := mem_inter.mp ha
  obtain ⟨hbt, hbg⟩ := mem_inter.mp hb
  by_contra hab
  have hsub : touched R t ⊆ touched R (t.erase a) := by
    intro i hi
    obtain ⟨hir, hmeet⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hir, not_disjoint_iff.mpr ?_⟩
    by_cases he : i = g
    · subst i
      exact ⟨b, mem_erase.mpr ⟨Ne.symm hab, hbt⟩, hbg⟩
    obtain ⟨e, het, hei⟩ := not_disjoint_iff.mp hmeet
    have hne : e ≠ a := fun ea => disjoint_left.mp (h.disjoint hir hg he) hei (ea ▸ hag)
    exact ⟨e, mem_erase.mpr ⟨hne, het⟩, hei⟩
  have hle := (card_le_card hsub).trans
    ((h.card_touched (t.erase a)).trans (card_le_card inter_subset_left))
  rw [card_erase_of_mem hat] at hle
  have := card_pos.mpr (show t.Nonempty from ⟨a, hat⟩)
  omega

theorem IsFeasible.touched_eq (h : IsFeasible H F) (hs : R ⊆ F)
    (ht : t ⊆ occupied R) : touched F t = touched R t := by
  refine Subset.antisymm (fun g hg => ?_) (touched_mono hs t)
  obtain ⟨hm, hd⟩ := mem_filter.mp hg
  obtain ⟨e, he, heg⟩ := not_disjoint_iff.mp hd
  obtain ⟨i, hi, hei⟩ := mem_biUnion.mp (ht he)
  have heq : g = i := by
    by_contra hne
    exact disjoint_left.mp (h.disjoint hm (hs hi) hne) heg hei
  exact mem_filter.mpr ⟨heq ▸ hi, hd⟩

/-- The residual family is exactly the triangles on spokes of three distinct
designated books, including triangles hit by the supplement. -/
theorem IsOptimal.residual_iff (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : R ⊆ books F) :
    t ∈ residual H F R ↔ t ∈ H ∧ t ⊆ occupied R \ core R ∧ (touched R t).card = 3 := by
  have hRF : R ⊆ F := Subset.trans hs (filter_subset _ _)
  rw [mem_residual]
  constructor
  · rintro ⟨ht, ha, hocc⟩
    have hc := (h.avoidable_structure h3 ht ha).1
    rw [h.feasible.touched_eq hRF hocc] at hc
    have har : Avoidable R t := fun _ hg => ha _ (hRF hg)
    exact ⟨ht, fun _ he => mem_sdiff.mpr
      ⟨hocc he, disjoint_left.mp har.disjoint_core he⟩, hc⟩
  · rintro ⟨ht, hsp, hcount⟩
    have hocc : t ⊆ occupied R := Subset.trans hsp sdiff_subset
    refine ⟨ht, ?_, hocc⟩
    intro g hg
    by_cases hd : Disjoint t (support g)
    · obtain ⟨v, hv⟩ := (h.feasible.valid g hg).nonempty
      exact ⟨v, hv, hd.mono_right (subset_support hv)⟩
    have htg : g ∈ touched F t := mem_filter.mpr ⟨hg, hd⟩
    rw [h.feasible.touched_eq hRF hocc] at htg
    have hgr := (mem_filter.mp htg).1
    have hone := (h.feasible.mono hRF).one_per_group (hcount.trans (h3 _ ht).symm) hgr
    obtain ⟨e, he, heg⟩ := not_disjoint_iff.mp hd
    have hnc := (mem_sdiff.mp (hsp he)).2
    by_contra! hbad
    apply hnc
    refine mem_biUnion.mpr ⟨g, hgr, mem_filter.mpr ⟨heg, fun v hv => ?_⟩⟩
    obtain ⟨a, hat, hav⟩ := not_disjoint_iff.mp (hbad v hv)
    have heq := card_le_one.mp hone e (mem_inter.mpr ⟨he, heg⟩) a
      (mem_inter.mpr ⟨hat, subset_support hv hav⟩)
    exact heq ▸ hav

/-- Every local neighbor disjoint from the given triangle must hit one of
the chosen opposite pages. -/
theorem IsOptimal.opposite_hit (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (ht : t ∈ residual H F R) (hu : u ∈ residual H F R) (htu : Disjoint t u)
    (hshare : ¬Disjoint (touched R u) (touched R t)) :
    ∃ g ∈ touched F t, ∀ v ∈ g, Disjoint t v → ¬Disjoint u v := by
  obtain ⟨ht', hat, _⟩ := mem_residual.mp ht
  obtain ⟨hu', hau, _⟩ := mem_residual.mp hu
  have hsh : ¬Disjoint (touched F t) (touched F u) :=
    fun hd => hshare (hd.symm.mono (touched_mono hs u) (touched_mono hs t))
  by_contra! hav
  refine h.shared_book h3 ht' hat hu' hau htu hsh fun g hg => ?_
  by_cases hd : Disjoint t (support g)
  · obtain ⟨v, hv, hd'⟩ := hau g hg
    exact ⟨v, hv, disjoint_union_left.mpr ⟨hd.mono_right (subset_support hv), hd'⟩⟩
  · obtain ⟨v, hv, hdv, hdv'⟩ := hav g (mem_filter.mpr ⟨hg, hd⟩)
    exact ⟨v, hv, disjoint_union_left.mpr ⟨hdv, hdv'⟩⟩

/-- A cover of the residual triangles using a given page. -/
def PageCover (T : Finset (Finset E)) (v C : Finset E) : Prop :=
  ∀ u ∈ T, ¬Disjoint u v → ∃ e ∈ u, e ∈ C

def HardPage (T : Finset (Finset E)) (v : Finset E) : Prop :=
  ¬ ∃ C, C.card ≤ 1 ∧ PageCover T v C

theorem HardPage.double (h : IsFeasible H F) (h3 : TripleSystem H)
    (hg : g ∈ F) (hv : u ∈ g) (hh : HardPage (residual H F R) u) :
    ∀ e ∈ u \ core F, ∃ t ∈ residual H F R, e ∈ t := by
  intro e he
  by_contra! hm
  apply hh
  refine ⟨(u \ core F).erase e, ?_, ?_⟩
  · rw [card_erase_of_mem he]
    have := h.two_outside_core h3 hg hv
    omega
  · intro t ht htu
    obtain ⟨a, ha, ha'⟩ := not_disjoint_iff.mp htu
    have hne : a ≠ e := fun h => hm t ht (h ▸ ha)
    have hdc := (mem_residual.mp ht).2.1.disjoint_core
    exact ⟨a, ha, mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨ha', disjoint_left.mp hdc ha⟩⟩⟩

/-- The union of the triangle and three opposite-page covers is a local cover. -/
theorem IsOptimal.local_cover (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (ht : t ∈ residual H F R) {n : ℕ}
    (hcost : ∀ g ∈ touched F t, ∃ v ∈ g, Disjoint t v ∧
      ∃ C, C.card ≤ n ∧ PageCover (residual H F R) v C) :
    ∃ C : Finset E, C.card ≤ 3 + 3 * n ∧
      ∀ u ∈ residual H F R, ¬Disjoint (touched R u) (touched R t) → ∃ e ∈ u, e ∈ C := by
  let A := touched F t
  have hex (g : PageGroup E) (hg : g ∈ A) :
      ∃ C : Finset E, C.card ≤ n ∧
        ∃ v ∈ g, Disjoint t v ∧ PageCover (residual H F R) v C := by
    obtain ⟨v, hv, hd, C, hc, hcov⟩ := hcost g hg
    exact ⟨C, hc, v, hv, hd, hcov⟩
  let f (g : PageGroup E) := if hg : g ∈ A then (hex g hg).choose else ∅
  have hf (g) (hg : g ∈ A) : (f g).card ≤ n ∧
      ∃ v ∈ g, Disjoint t v ∧ PageCover (residual H F R) v (f g) := by
    simpa [f, hg] using (hex g hg).choose_spec
  obtain ⟨htH, hat, _⟩ := mem_residual.mp ht
  have hA : A.card = 3 := (h.avoidable_structure h3 htH hat).1
  refine ⟨t ∪ A.biUnion f, ?_, ?_⟩
  · apply (card_union_le _ _).trans
    rw [h3 _ htH]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ g ∈ A, (f g).card := card_biUnion_le
      _ ≤ ∑ _ ∈ A, n := sum_le_sum fun g hg => (hf g hg).1
      _ = _ := by simp [hA]
  · intro u hu hshare
    by_cases hd : Disjoint t u
    · obtain ⟨g, hg, hhit⟩ := h.opposite_hit h3 hs ht hu hd hshare
      obtain ⟨v, hv, hdv, hcov⟩ := (hf g hg).2
      obtain ⟨e, he, he'⟩ := hcov _ hu (hhit v hv hdv)
      exact ⟨e, he, mem_union_right _ (mem_biUnion.mpr ⟨g, hg, he'⟩)⟩
    · obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hd
      exact ⟨e, he', mem_union_left _ he⟩

/-- Three triangle edges and six opposite spokes always suffice locally. -/
theorem IsOptimal.local_nine (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (ht : t ∈ residual H F R) :
    ∃ C : Finset E, C.card ≤ 9 ∧
      ∀ u ∈ residual H F R, ¬Disjoint (touched R u) (touched R t) → ∃ e ∈ u, e ∈ C := by
  refine h.local_cover h3 hs ht (n := 2) fun g hg => ?_
  have hgF := (mem_filter.mp hg).1
  obtain ⟨v, hv, hd⟩ := (mem_residual.mp ht).2.1 g hgF
  refine ⟨v, hv, hd, v \ core F, h.feasible.two_outside_core h3 hgF hv, ?_⟩
  intro u hu hhit
  obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hhit
  exact ⟨e, he, mem_sdiff.mpr
    ⟨he', disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core he⟩⟩

/-- With no six-edge local cover, every residual triangle uses at least
one book whose opposite page is hard. -/
theorem IsOptimal.hard_opposite (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (ht : t ∈ residual H F R) (hn : ¬LocalSix (residual H F R) R) :
    ∃ g ∈ touched F t, ∃ v ∈ g, Disjoint t v ∧ HardPage (residual H F R) v := by
  by_contra! hno
  refine hn ⟨t, ht, h.local_cover h3 hs ht (n := 1) ?_⟩
  intro g hg
  obtain ⟨v, hv, hd⟩ := (mem_residual.mp ht).2.1 _ (mem_filter.mp hg).1
  exact ⟨v, hv, hd, not_not.mp (hno _ hg _ hv hd)⟩

/-! ### The directed three-cycle argument -/

/-- Indices of the three pages in cyclic order. -/
def nextPage (i : Fin 3) := i + 1
def prevPage (i : Fin 3) := nextPage (nextPage i)

@[simp] theorem next_prev_page : ∀ i, nextPage (prevPage i) = i := by decide
@[simp] theorem prev_next_page : ∀ i, prevPage (nextPage i) = i := by decide
@[simp] theorem prev_prev_page : ∀ i, prevPage (prevPage i) = nextPage i := by decide

/-- Directed page incidences around a residual triangle, as in the last
case of the deterministic-cover argument. Here `a i` is its i-th page,
`s i` is the opposite page, and `b i` is the second predecessor of both
pages of that book. Only values of `arc` on directed steps matter. -/
structure PageFrame (T : Finset (Finset E)) (R : GroupFamily E) (t : Finset E) where
  a : Fin 3 → Finset E
  s : Fin 3 → Finset E
  b : Fin 3 → Finset E
  arc : Finset E → Finset E → E
  step : Finset E → Finset E → Prop
  opposite : ∀ i, s i ≠ a i
  incoming : ∀ i w, step w (a i) ∨ step w (s i) → w = a (prevPage i) ∨ w = b i
  outgoing : ∀ i y, step (a i) y → y = a (nextPage i) ∨ y = s (nextPage i)
  main : ∀ i, step (a i) (a (nextPage i)) ∧
    t = {arc (a i) (a (nextPage i)), arc (a (nextPage i)) (a (prevPage i)),
      arc (a (prevPage i)) (a i)}
  visit : ∀ u ∈ T, ¬Disjoint (touched R u) (touched R t) →
    ∃ i w x, (x = a i ∨ x = s i) ∧ step w x ∧ arc w x ∈ u
  cycle : ∀ u ∈ T, ∀ w x, step w x → arc w x ∈ u →
    ∃ y, step x y ∧ step y w ∧ u = {arc w x, arc x y, arc y w}

namespace PageFrame

variable {T : Finset (Finset E)} (D : PageFrame T R t)

def edge (i : Fin 3) := D.arc (D.a i) (D.a (nextPage i))
def Repeated (i : Fin 3) : Prop := ∃ u ∈ T, u ≠ t ∧ D.edge i ∈ u

theorem repeats (hr : ∃ u ∈ T, u ≠ t ∧ ¬Disjoint u t) : ∃ i, D.Repeated i := by
  obtain ⟨u, hu, hne, hd⟩ := hr
  obtain ⟨e, heu, het⟩ := not_disjoint_iff.mp hd
  rw [(D.main 0).2, mem_insert, mem_insert, mem_singleton] at het
  rcases het with rfl | rfl | rfl
  · exact ⟨0, u, hu, hne, heu⟩
  · exact ⟨1, u, hu, hne, heu⟩
  · exact ⟨2, u, hu, hne, heu⟩

theorem repeated_predecessor (i) (hr : D.Repeated i) : D.s (prevPage i) = D.b i := by
  obtain ⟨u, hu, hne, he⟩ := hr
  obtain ⟨y, hxy, hyw, heq⟩ := D.cycle u hu _ _ (D.main i).1 he
  rcases D.outgoing _ _ hxy with rfl | rfl
  · exact False.elim (hne (heq.trans (D.main i).2.symm))
  · exact (D.incoming i _ (Or.inl hyw)).resolve_left (D.opposite _)

include D in
theorem local_six (ht : t ∈ T) (hr : ∃ u ∈ T, u ≠ t ∧ ¬Disjoint u t) :
    LocalSix T R := by
  classical
  let f (i : Fin 3) := D.arc (D.b i) (D.s i)
  let g (i : Fin 3) := if D.Repeated i then D.edge i else D.arc (D.b i) (D.a i)
  let C := univ.image f ∪ univ.image g
  have hf (i) : f i ∈ C := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hg (i) : g i ∈ C := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  refine ⟨t, ht, C, ?_, ?_⟩
  · exact (card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans (by simp))
  intro u hu hshare
  rw [← not_disjoint_iff]
  intro hd
  have hne : u ≠ t := by
    rintro rfl
    obtain ⟨i, hi⟩ := D.repeats hr
    have hmem : D.edge i ∈ u := by
      apply (congrArg (fun s => D.edge i ∈ s) (D.main i).2).mpr
      exact mem_insert_self _ _
    exact disjoint_left.mp hd hmem (by simpa [g, hi] using hg i)
  have hno (i) : D.edge i ∉ u := by
    intro hi
    have hrep : D.Repeated i := ⟨u, hu, hne, hi⟩
    exact disjoint_left.mp hd hi (by simpa [g, hrep] using hg i)
  obtain ⟨i, w, hw, hwu⟩ : ∃ i w, D.step w (D.a i) ∧ D.arc w (D.a i) ∈ u := by
    obtain ⟨i, w, x, hx, hw, hwu⟩ := D.visit u hu hshare
    rcases hx with rfl | rfl
    · exact ⟨i, w, hw, hwu⟩
    rcases D.incoming i _ (Or.inr hw) with rfl | rfl
    · obtain ⟨y, _, hyw, heq⟩ := D.cycle u hu _ _ hw hwu
      exact ⟨prevPage i, y, hyw, by rw [heq]; simp⟩
    · exact False.elim (disjoint_left.mp hd hwu (hf i))
  have hwb : w = D.b i := by
    refine (D.incoming i _ (Or.inl hw)).resolve_left ?_
    rintro rfl
    exact hno (prevPage i) (by simpa [edge] using hwu)
  subst w
  have hrep : D.Repeated i := by
    by_contra hnr
    exact disjoint_left.mp hd hwu (by simpa [g, hnr] using hg i)
  obtain ⟨y, hxy, hyw, heq⟩ := D.cycle u hu _ _ hw hwu
  rcases D.outgoing _ _ hxy with rfl | rfl
  · exact hno i (by rw [heq]; simp [edge])
  have hb := D.repeated_predecessor i hrep
  have hy : D.s (nextPage i) = D.b (prevPage i) := by
    rw [← hb] at hyw
    exact (D.incoming (prevPage i) _ (Or.inr hyw)).resolve_left
      (by simpa using D.opposite (nextPage i))
  have hmem : f (prevPage i) ∈ u := by
    rw [heq]
    simp [f, ← hy, hb]
  exact disjoint_left.mp hd hmem (hf _)

end PageFrame

/-- The remaining geometric part of the no-local-cover case. Hardness is
only required on active books. Directed page data suffice around a triangle
sharing a spoke with another residual triangle. -/
def PageGeometry (H : Finset (Finset E)) (F B : GroupFamily E) : Prop :=
  ∀ R ⊆ B, let T := residual H F R
           ¬LocalSix T R →
             (∀ g ∈ touched R (T.biUnion id), ∀ v ∈ g, HardPage T v) ∧
             (∀ t ∈ T, (∃ u ∈ T, u ≠ t ∧ ¬Disjoint u t) → Nonempty (PageFrame T R t))

theorem PageGeometry.dichotomy (hp : PageGeometry H F B) (h : IsFeasible H F)
    (h3 : TripleSystem H) (hs : B ⊆ books F) : ResidualDichotomy H F B := by
  intro R hR
  let T := residual H F R
  let A := touched R (T.biUnion id)
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨hard, frame⟩ := hp R hR hn
  have hAF : A ⊆ F :=
    Subset.trans (filter_subset _ _) (Subset.trans hR (Subset.trans hs (filter_subset _ _)))
  intro e he
  obtain ⟨heo, henc⟩ := mem_sdiff.mp he
  obtain ⟨g, hg, heg⟩ := mem_biUnion.mp heo
  obtain ⟨v, hv, hev⟩ := mem_biUnion.mp heg
  have hnf : e ∉ core F := by
    intro hec
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp hec
    have hgi : g = i := by
      by_contra hne
      exact disjoint_left.mp (h.disjoint (hAF hg) hi hne)
        (subset_support hv hev) (fixed_subset i hei)
    exact henc (mem_biUnion.mpr ⟨i, hgi ▸ hg, hei⟩)
  obtain ⟨t, ht, het⟩ := (hard g hg v hv).double h h3 (hAF hg) hv e
    (mem_sdiff.mpr ⟨hev, hnf⟩)
  refine ⟨t, ⟨ht, het⟩, fun u hu => ?_⟩
  by_contra hne
  have hr : ∃ u ∈ T, u ≠ t ∧ ¬Disjoint u t :=
    ⟨u, hu.1, hne, not_disjoint_iff.mpr ⟨e, hu.2, het⟩⟩
  obtain ⟨D⟩ := frame _ ht hr
  exact hn (D.local_six ht hr)

theorem IsFeasible.tau_residual_six_of_geometry (h : IsFeasible H F) (h3 : TripleSystem H)
    (hB : B ⊆ books F) (hp : PageGeometry H F B) :
    tau (residual H F B) ≤ 6 * (nu H - F.card) :=
  h.tau_residual_six h3 hB (hp.dichotomy h h3 hB)

/-- In a residual packing only one edge is needed for the central triangle.
Consequently a single nonhard opposite page yields a six-edge local cover. -/
theorem IsOptimal.all_opposites_hard (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (hn : ¬LocalSix (residual H F R) R) (hp : IsPacking H (residual H F R))
    (ht : t ∈ residual H F R) (hg : g ∈ touched F t) (hv : v ∈ g) (hd : Disjoint t v) :
    HardPage (residual H F R) v := by
  rintro ⟨C, hc, hcov⟩
  obtain ⟨htH, hat, _⟩ := mem_residual.mp ht
  obtain ⟨e, he⟩ := h3.ne htH
  let A := (touched F t).erase g
  have hA : A.card = 2 := by
    unfold A
    rw [card_erase_of_mem hg,
      (h.avoidable_structure h3 htH hat).1]
  have hsA : A ⊆ F := Subset.trans (erase_subset _ _) (filter_subset _ _)
  let f (i : PageGroup E) := if hi : i ∈ F then (hat i hi).choose else ∅
  have hf (i) (hi : i ∈ F) : f i ∈ i ∧ Disjoint t (f i) := by
    simpa [f, hi] using (hat i hi).choose_spec
  let D := A.biUnion fun i => f i \ core F
  have hD : D.card ≤ 4 := by
    calc
      _ ≤ ∑ i ∈ A, (f i \ core F).card := card_biUnion_le
      _ ≤ ∑ _ ∈ A, 2 :=
        sum_le_sum fun i hi => h.feasible.two_outside_core h3 (hsA hi) (hf i (hsA hi)).1
      _ = _ := by simp [hA]
  refine hn ⟨t, ht, {e} ∪ (C ∪ D), ?_, ?_⟩
  · have := card_union_le ({e} : Finset E) (C ∪ D)
    rw [card_singleton] at this
    have := card_union_le C D
    omega
  intro u hu hshare
  by_cases htu : t = u
  · exact ⟨e, htu ▸ he, by simp⟩
  obtain ⟨i, hi, hh⟩ := h.opposite_hit h3 hs ht hu (hp.2 ht hu htu) hshare
  by_cases hig : i = g
  · subst i
    obtain ⟨a, ha, hac⟩ := hcov u hu (hh v hv hd)
    exact ⟨a, ha, mem_union_right _ (mem_union_left _ hac)⟩
  · have hif := hf i (mem_filter.mp hi).1
    obtain ⟨a, ha, haf⟩ := not_disjoint_iff.mp (hh _ hif.1 hif.2)
    have hanc := disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core ha
    have haD : a ∈ D := mem_biUnion.mpr
      ⟨i, mem_erase.mpr ⟨hig, hi⟩, mem_sdiff.mpr ⟨haf, hanc⟩⟩
    exact ⟨a, ha, mem_union_right _ (mem_union_right _ haD)⟩

/-- Once repeated spokes have been excluded, both pages of every active
book are hard. The first hard page is used, so the argument applies again
with the two pages interchanged. -/
theorem IsOptimal.active_hard (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ books F)
    (hn : ¬LocalSix (residual H F R) R) (hp : IsPacking H (residual H F R))
    (hg : g ∈ touched R ((residual H F R).biUnion id)) (hv : v ∈ g) :
    HardPage (residual H F R) v := by
  have hRF : R ⊆ F := Subset.trans hs (filter_subset _ _)
  obtain ⟨hgr, hd⟩ := mem_filter.mp hg
  obtain ⟨e, he, heg⟩ := not_disjoint_iff.mp hd
  obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
  have hgf := hRF hgr
  have hgt : g ∈ touched F t := mem_filter.mpr ⟨hgf, not_disjoint_iff.mpr ⟨e, het, heg⟩⟩
  obtain ⟨w, hw, htw⟩ := (mem_residual.mp ht).2.1 g hgf
  have hhard := h.all_opposites_hard h3 hRF hn hp ht hgt hw htw
  by_cases hne : v = w
  · exact hne ▸ hhard
  have hpair : ({v,w} : PageGroup E) = g :=
    eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hw))
      (by rw [card_pair hne, (mem_filter.mp (hs hgr)).2])
  obtain ⟨u, hu, huw⟩ : ∃ u ∈ residual H F R, ¬Disjoint u w := by
    by_contra! hall
    exact hhard ⟨∅, by simp, fun u hu hhit => False.elim (hhit (hall u hu))⟩
  have hgu : g ∈ touched F u :=
    mem_filter.mpr ⟨hgf, fun hdu => huw (hdu.mono_right (subset_support hw))⟩
  refine h.all_opposites_hard h3 hRF hn hp hu hgu hv ?_
  obtain ⟨a, ha, had⟩ := (mem_residual.mp hu).2.1 g hgf
  rw [← hpair, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact had
  · contradiction

/-- To finish the geometric part, it is enough to construct the local
directed page incidences around any repeated spoke in the no-local case.
The argument then recovers hardness and the exact count of active spokes. -/
theorem IsOptimal.geometry_of_frames (h : IsOptimal H F) (h3 : TripleSystem H)
    (hB : B ⊆ books F)
    (hframes : ∀ R ⊆ B, let T := residual H F R
                ¬LocalSix T R → ∀ t ∈ T, (∃ u ∈ T, u ≠ t ∧ ¬Disjoint u t) →
                  Nonempty (PageFrame T R t)) : PageGeometry H F B := by
  intro R hR T hn
  have hfr := hframes R hR hn
  have hp : IsPacking H T := by
    refine ⟨fun _ ht => (mem_residual.mp ht).1, ?_⟩
    intro t ht u hu hne
    by_contra hd
    have hr : ∃ w ∈ T, w ≠ u ∧ ¬Disjoint w u := ⟨t, ht, hne, hd⟩
    obtain ⟨D⟩ := hfr u hu hr
    exact hn (D.local_six hu hr)
  exact ⟨fun _ hg _ hv => h.active_hard h3 (Subset.trans hR hB) hn hp hg hv, hfr⟩

/-! ### Reassembling a deterministic graph cover -/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {L K : GroupFamily (Sym2 V)} {T : Finset (Sym2 V)}

theorem IsOptimal.missed_mem_residual (h : IsOptimal (triangles G) L)
    (ht : T ∈ triangles G) (hd : Disjoint T (core L ∪ supplement G L)) :
    T ∈ residual (triangles G) L (books L) := by
  have ha : Avoidable L T := fun _ hg => h.feasible.avoiding ht hd hg
  obtain ⟨_, hs, hocc⟩ := h.avoidable_structure (triangles_triple G) ht ha
  exact mem_residual.mpr ⟨ht, ha, Subset.trans hocc (occupied_mono hs)⟩

/-- Exact contribution of the core and supplement, with a residual cover
supported on the designated subset of books. -/
theorem IsFeasible.deterministic_residual (h : IsFeasible (triangles G) L)
    (hmiss : ∀ T ∈ triangles G, Disjoint T (core L ∪ supplement G L) → T ⊆ occupied K) :
    coveringNumber G + 2 * (books L).card ≤
      3 * L.card + (supplement G L).card + tau (residual (triangles G) L K) := by
  have h3 : TripleSystem (residual (triangles G) L K) :=
    fun t ht => triangles_triple G t (mem_residual.mp ht).1
  obtain ⟨C, hC, hc⟩ := h3.exists_cover
  have hcov : IsCover (triangles G) ((core L ∪ supplement G L) ∪ C) := by
    intro t ht
    by_cases hd : Disjoint t (core L ∪ supplement G L)
    · have ha : Avoidable L t := fun _ hg => h.avoiding ht hd hg
      obtain ⟨e, he, he'⟩ := hC t (mem_residual.mpr ⟨ht, ha, hmiss _ ht hd⟩)
      exact ⟨e, he, mem_union_right _ he'⟩
    · obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hd
      exact ⟨e, he, mem_union_left _ he'⟩
  have hle := hcov.tau_le.trans (card_union_le _ _)
  have := h.initial_size
  unfold coveringNumber
  omega

/-- An unconditional deterministic cover, without block normalization. -/
theorem IsOptimal.deterministic_nine (h : IsOptimal (triangles G) L) :
    coveringNumber G + 2 * (books L).card ≤ 3 * L.card + (supplement G L).card +
      9 * (packingNumber G - L.card) := by
  have hh := h.feasible.deterministic_residual (K := books L)
    (fun _ ht hd => (mem_residual.mp (h.missed_mem_residual ht hd)).2.2)
  exact hh.trans (Nat.add_le_add_left (h.feasible.tau_residual_nine
    (triangles_triple G) (books L)) _)

/-- The paper's deterministic-cover cost under the local dichotomy and
the reduction of missed triangles to the designated ordinary books. -/
theorem IsFeasible.deterministic_six (h : IsFeasible (triangles G) L)
    (hK : K ⊆ books L) (hD : ResidualDichotomy (triangles G) L K)
    (hmiss : ∀ T ∈ triangles G, Disjoint T (core L ∪ supplement G L) → T ⊆ occupied K) :
    coveringNumber G + 2 * (books L).card ≤ 3 * L.card + (supplement G L).card +
      6 * (packingNumber G - L.card) := by
  exact (h.deterministic_residual hmiss).trans
    (Nat.add_le_add_left (h.tau_residual_six (triangles_triple G) hK hD) _)

end Tuza
