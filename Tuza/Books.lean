import Tuza.Covers

/-!
# Singles, books and the optimization rule

A page is an edge set belonging to `H`. A group is an unordered family of pages.
The support and packing counts apply to any 3-uniform family. We use an explicit
one-edge intersection for the two pages of a book.
-/

namespace Tuza

open Finset

variable {E : Type*} [DecidableEq E]

abbrev PageGroup (E : Type*) := Finset (Finset E)
abbrev GroupFamily (E : Type*) := Finset (PageGroup E)

/-- The edges supplied by one group. -/
def support (g : PageGroup E) : Finset E := g.biUnion id

/-- The union of supports, denoted by O in the paper. -/
def occupied (F : GroupFamily E) : Finset E := F.biUnion support

/-- A group consists of a single page or two distinct pages sharing one edge. -/
def ValidGroup (H : Finset (Finset E)) (g : PageGroup E) : Prop :=
  (∃ t ∈ H, g = {t}) ∨
  (∃ t ∈ H, ∃ u ∈ H, t ≠ u ∧ (t ∩ u).card = 1 ∧ g = {t, u})

/-- Groups in a feasible family share no edges. -/
structure IsFeasible (H : Finset (Finset E)) (F : GroupFamily E) : Prop where
  valid : ∀ g ∈ F, ValidGroup H g
  disjoint : (F : Set (PageGroup E)).PairwiseDisjoint support

def books (F : GroupFamily E) : GroupFamily E := F.filter fun g => g.card = 2

/-- Each single scores three and each book scores four. -/
def score (F : GroupFamily E) : ℕ := 3 * F.card + (books F).card

/-- Maximize score, breaking ties by minimizing the number of groups. -/
structure IsOptimal (H : Finset (Finset E)) (F : GroupFamily E) : Prop where
  feasible : IsFeasible H F
  maximal : ∀ {G}, IsFeasible H G → score G ≤ score F
  fewest : ∀ {G}, IsFeasible H G → score G = score F → F.card ≤ G.card

variable {H P : Finset (Finset E)} {F G R : GroupFamily E} {g g' : PageGroup E}
  {t u : Finset E}

@[simp] theorem support_singleton (t : Finset E) : support {t} = t := by
  simp [support]

@[simp] theorem support_pair (t u : Finset E) : support {t, u} = t ∪ u := by
  simp [support]

@[simp] theorem occupied_singleton (g : PageGroup E) : occupied {g} = support g := by
  simp [occupied]

theorem subset_support (ht : t ∈ g) : t ⊆ support g :=
  fun _ he => mem_biUnion.mpr ⟨t, ht, he⟩

theorem support_subset_occupied (hg : g ∈ F) : support g ⊆ occupied F :=
  fun _ he => mem_biUnion.mpr ⟨g, hg, he⟩

theorem ValidGroup.subset (h : ValidGroup H g) : g ⊆ H := by
  rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, u, hu, _, _, rfl⟩
  · exact singleton_subset_iff.mpr ht
  · exact insert_subset ht (singleton_subset_iff.mpr hu)

theorem ValidGroup.nonempty (h : ValidGroup H g) : g.Nonempty := by
  rcases h with ⟨t, _, rfl⟩ | ⟨t, _, u, _, _, _, rfl⟩ <;> simp

/-- Single supports have size three and book supports have size five. -/
theorem ValidGroup.card_support (h : ValidGroup H g) (h3 : TripleSystem H) :
    (support g).card = 3 + if g.card = 2 then 2 else 0 := by
  rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, u, hu, hne, hinter, rfl⟩
  · simp [h3 t ht]
  · rw [support_pair, card_pair hne, ite_eq_left rfl]
    have h := card_union_add_card_inter t u
    rw [hinter, h3 t ht, h3 u hu] at h
    omega

theorem ValidGroup.support_nonempty (h : ValidGroup H g) (h3 : TripleSystem H) :
    (support g).Nonempty := by
  rw [← card_pos, h.card_support h3]
  omega

theorem IsFeasible.card_occupied (h : IsFeasible H F) (h3 : TripleSystem H) :
    (occupied F).card = 3 * F.card + 2 * (books F).card := by
  unfold occupied
  rw [card_biUnion h.disjoint]
  calc
    _ = ∑ g ∈ F, (3 + if g.card = 2 then 2 else 0) :=
      sum_congr rfl fun g hg => (h.valid g hg).card_support h3
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter (fun g : PageGroup E => g.card = 2) (fun _ => 2)]
      simp [books, Nat.mul_comm]

theorem feasible_empty (H : Finset (Finset E)) : IsFeasible H ∅ := by
  constructor <;> simp

theorem ValidGroup.feasible (h : ValidGroup H g) : IsFeasible H {g} := by
  constructor <;> simp [h]

theorem IsFeasible.mono (h : IsFeasible H F) (hGF : G ⊆ F) : IsFeasible H G :=
  ⟨fun g hg => h.valid g (hGF hg), fun _ hg _ hg' => h.disjoint (hGF hg) (hGF hg')⟩

theorem IsFeasible.union (hF : IsFeasible H F) (hG : IsFeasible H G)
    (hd : Disjoint (occupied F) (occupied G)) : IsFeasible H (F ∪ G) := by
  constructor
  · intro g hg
    exact (mem_union.mp hg).elim (hF.valid g) (hG.valid g)
  · rw [coe_union, Set.pairwiseDisjoint_union]
    exact ⟨hF.disjoint, hG.disjoint, fun _ hg _ hg' _ =>
      hd.mono (support_subset_occupied hg) (support_subset_occupied hg')⟩

/-- Score is additive on disjoint subfamilies. -/
theorem score_union (h : Disjoint F G) : score (F ∪ G) = score F + score G := by
  unfold score books
  rw [card_union_of_disjoint h, filter_union, card_union_of_disjoint
    (h.mono (filter_subset _ _) (filter_subset _ _))]
  omega

omit [DecidableEq E] in
theorem score_single (t : Finset E) : score {{t}} = 3 := by
  simp [score, books]

theorem score_book (hne : t ≠ u) : score {{t, u}} = 4 := by
  unfold score books
  rw [filter_eq_self.mpr (by simp [card_pair hne])]
  simp

theorem exists_optimal (H : Finset (Finset E)) : ∃ F, IsOptimal H F := by
  classical
  let S := H.powerset.powerset.filter (IsFeasible H)
  have hmem (F) : F ∈ S ↔ IsFeasible H F := by
    simp only [S, mem_filter, mem_powerset]
    exact ⟨And.right, fun h => ⟨fun g hg => mem_powerset.mpr (h.valid g hg).subset, h⟩⟩
  obtain ⟨G, hG, hmax⟩ := exists_max_image S score ⟨∅, (hmem _).mpr (feasible_empty H)⟩
  let T := S.filter fun F => score F = score G
  obtain ⟨F, hF, hmin⟩ :=
    exists_min_image T card ⟨G, mem_filter.mpr ⟨hG, rfl⟩⟩
  obtain ⟨hFS, heq⟩ := mem_filter.mp hF
  refine ⟨F, (hmem _).mp hFS, ?_, ?_⟩
  · intro R hR
    rw [heq]
    exact hmax R ((hmem _).mpr hR)
  · intro R hR hscore
    exact hmin R (mem_filter.mpr ⟨(hmem _).mpr hR, hscore.trans heq⟩)

/-- Select one page per group, requiring the selected pages to satisfy a predicate.
This allows the same packing argument to be used in local exchanges. -/
theorem IsFeasible.select_pages (h : IsFeasible H F) (h3 : TripleSystem H)
    (Q : Finset E → Prop) (hQ : ∀ g ∈ F, ∃ u ∈ g, Q u) :
    ∃ P, IsPacking H P ∧ P.card = F.card ∧ ∀ u ∈ P, Q u ∧ u ⊆ occupied F := by
  let f (g : PageGroup E) := if hg : g ∈ F then (hQ g hg).choose else ∅
  have hf (g) (hg : g ∈ F) : f g ∈ g ∧ Q (f g) := by
    simpa [f, hg] using (hQ g hg).choose_spec
  have hmem (g) (hg : g ∈ F) : f g ∈ H := (h.valid g hg).subset (hf g hg).1
  have hdis {g g'} (hg : g ∈ F) (hg' : g' ∈ F) (hne : g ≠ g') : Disjoint (f g) (f g') :=
    (h.disjoint hg hg' hne).mono (subset_support (hf g hg).1) (subset_support (hf g' hg').1)
  refine ⟨F.image f, ⟨?_, ?_⟩, card_image_iff.mpr ?_, ?_⟩
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hu
    exact hmem _ hg
  · intro t ht u hu hne
    obtain ⟨g, hg, rfl⟩ := mem_image.mp ht
    obtain ⟨g', hg', rfl⟩ := mem_image.mp hu
    exact hdis hg hg' (fun he => hne (congrArg f he))
  · intro g hg g' hg' heq
    by_contra hne
    obtain ⟨e, he⟩ := h3.ne (hmem _ hg)
    exact disjoint_left.mp (hdis hg hg' hne) he (heq ▸ he)
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hu
    exact ⟨(hf g hg).2, Subset.trans (subset_support (hf g hg).1) (support_subset_occupied hg)⟩

/-- Every feasible family gives a packing with one triangle per group. -/
theorem IsFeasible.card_le_nu (h : IsFeasible H F) (h3 : TripleSystem H) :
    F.card ≤ nu H := by
  obtain ⟨P, hP, hsize, _⟩ := h.select_pages h3 (fun _ => True) (by
    intro g hg
    obtain ⟨t, ht⟩ := (h.valid g hg).nonempty
    exact ⟨t, ht, trivial⟩)
  exact hsize.ge.trans hP.card_le

/-- Convert every packed page into a single. -/
def allSingles (P : Finset (Finset E)) : GroupFamily E := P.image fun t => {t}

theorem IsPacking.feasible (h : IsPacking H P) : IsFeasible H (allSingles P) := by
  constructor
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
    exact Or.inl ⟨t, h.1 ht, rfl⟩
  · intro g hg g' hg' hne
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg'
    simp only [Function.onFun, support_singleton]
    exact h.2 ht hu (fun he => hne (congrArg singleton he))

theorem score_allSingles (P : Finset (Finset E)) : score (allSingles P) = 3 * P.card := by
  have he : books (allSingles P) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
    simp
  rw [score, he, allSingles, card_image_of_injective _ singleton_injective]
  simp

/-- A maximum packing considered as singles scores three times the packing number. -/
theorem IsOptimal.three_nu_le_score (h : IsOptimal H F) : 3 * nu H ≤ score F := by
  obtain ⟨P, hP, hcard⟩ := exists_packing H
  rw [← hcard, ← score_allSingles]
  exact h.maximal hP.feasible

theorem IsOptimal.deficit_le_books (h : IsOptimal H F) :
    3 * (nu H - F.card) ≤ (books F).card := by
  have hs := h.three_nu_le_score
  unfold score at hs
  omega

/-! ### Local exchanges -/

theorem IsFeasible.disjoint_of_occupied (hF : IsFeasible H F) (h3 : TripleSystem H)
    (hd : Disjoint (occupied F) (occupied G)) : Disjoint F G := by
  refine disjoint_left.mpr fun g hg hg' => ?_
  obtain ⟨e, he⟩ := (hF.valid g hg).support_nonempty h3
  exact disjoint_left.mp hd (support_subset_occupied hg he) (support_subset_occupied hg' he)

/-- An exchange cannot increase score, and a score tie cannot save groups. -/
theorem IsOptimal.exchange (h : IsOptimal H F) (h3 : TripleSystem H)
    (hR : R ⊆ F) (hG : IsFeasible H G) (hd : Disjoint (occupied G) (occupied (F \ R))) :
    score G ≤ score R ∧ (score G = score R → R.card ≤ G.card) := by
  have hnew := hG.union (h.feasible.mono sdiff_subset) hd
  have hdis := hG.disjoint_of_occupied h3 hd
  have hs := h.maximal hnew
  have hold : score F = score R + score (F \ R) :=
    (congrArg score (union_sdiff_of_subset hR)).symm.trans (score_union disjoint_sdiff)
  rw [score_union hdis, hold] at hs
  refine ⟨by omega, fun he => ?_⟩
  have hc := h.fewest hnew (by rw [score_union hdis, he, ← hold])
  rw [card_union_of_disjoint hdis] at hc
  have := card_sdiff_add_card_eq_card hR
  omega

/-- A score- and size-preserving exchange yields another optimal family. -/
theorem IsOptimal.exchange_optimal (h : IsOptimal H F) (h3 : TripleSystem H)
    (hR : R ⊆ F) (hG : IsFeasible H G) (hd : Disjoint (occupied G) (occupied (F \ R)))
    (hs : score G = score R) (hc : G.card = R.card) : IsOptimal H (G ∪ (F \ R)) := by
  have hdis := hG.disjoint_of_occupied h3 hd
  have hscore : score (G ∪ (F \ R)) = score F := by
    rw [score_union hdis, hs, ← score_union disjoint_sdiff, union_sdiff_of_subset hR]
  have hcard : (G ∪ (F \ R)).card = F.card := by
    rw [card_union_of_disjoint hdis, hc, ← card_union_of_disjoint disjoint_sdiff,
      union_sdiff_of_subset hR]
  refine ⟨hG.union (h.feasible.mono sdiff_subset) hd, ?_, ?_⟩
  · intro S hS
    exact (h.maximal hS).trans hscore.ge
  · intro S hS he
    exact hcard.le.trans (h.fewest hS (he.trans hscore))

/-- A triangle disjoint from every group could be added as a new single. -/
theorem IsOptimal.occupied_cover (h : IsOptimal H F) (h3 : TripleSystem H) :
    IsCover H (occupied F) := by
  intro t ht
  rw [← not_disjoint_iff]
  intro hd
  have hs : ValidGroup H {t} := Or.inl ⟨t, ht, rfl⟩
  have he := (h.exchange h3 (empty_subset F) hs.feasible (by simpa using hd)).1
  rw [score_single] at he
  simp [score, books] at he

theorem IsFeasible.disjoint_rest (h : IsFeasible H F) (hg : g ∈ F) :
    Disjoint (support g) (occupied (F \ {g})) := by
  refine (disjoint_biUnion_right _ _ _).mpr fun i hi => ?_
  obtain ⟨hmem, hne⟩ := mem_sdiff.mp hi
  exact h.disjoint hg hmem (fun he => hne (mem_singleton.mpr he.symm))

/-- A page can never be attached to a single using only unoccupied edges. -/
theorem IsOptimal.no_attachment (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ H) (hu : {u} ∈ F) (hinter : (t ∩ u).card = 1) :
    ¬Disjoint t (occupied (F \ {{u}})) := by
  intro hd
  have huH := (h.feasible.valid _ hu).subset (mem_singleton_self u)
  have hne : t ≠ u := by
    rintro rfl
    rw [inter_self, h3 _ ht] at hinter
    contradiction
  have hb : ValidGroup H {t, u} := Or.inr ⟨t, ht, u, huH, hne, hinter, rfl⟩
  have hdu := h.feasible.disjoint_rest hu
  rw [support_singleton] at hdu
  have he := (h.exchange h3 (singleton_subset_iff.mpr hu) hb.feasible
    (by rw [occupied_singleton, support_pair]; exact disjoint_union_left.mpr ⟨hd, hdu⟩)).1
  rw [score_book hne, score_single] at he
  omega

theorem IsFeasible.disjoint_parts (h : IsFeasible H F) (hR : R ⊆ F) :
    Disjoint (occupied R) (occupied (F \ R)) := by
  refine (disjoint_biUnion_left _ _ _).mpr fun g hg =>
    (disjoint_biUnion_right _ _ _).mpr fun i hi => ?_
  obtain ⟨hmem, hne⟩ := mem_sdiff.mp hi
  exact h.disjoint (hR hg) hmem (fun he => hne (he ▸ hg))

theorem occupied_allSingles (P : Finset (Finset E)) :
    occupied (allSingles P) = P.biUnion id := by
  ext
  simp [occupied, allSingles]

/-- If the affected groups can each keep a page avoiding a new triangle, at
least three books must be affected. Each retained page costs at most one
point, while the new triangle earns three. -/
theorem IsOptimal.three_books (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ H) (hR : R ⊆ F) (hd : Disjoint t (occupied (F \ R)))
    (hkeep : ∀ g ∈ R, ∃ u ∈ g, Disjoint t u) : 3 ≤ (books R).card := by
  obtain ⟨P, hP, hsize, hsel⟩ := (h.feasible.mono hR).select_pages h3 (Disjoint t) hkeep
  have htp (u) (hu : u ∈ P) := (hsel u hu).1
  have htP : t ∉ P := by
    intro hm
    obtain ⟨e, he⟩ := h3.ne ht
    exact disjoint_left.mp (htp t hm) he he
  have hrest := h.feasible.disjoint_parts hR
  have hnew := (hP.insert ht htp).feasible
  have he := (h.exchange h3 hR hnew (by
    rw [occupied_allSingles, biUnion_insert, disjoint_union_left]
    exact ⟨hd, (disjoint_biUnion_left _ _ _).mpr fun u hu => hrest.mono_left (hsel u hu).2⟩)).1
  rw [score_allSingles, card_insert_of_notMem htP, hsize, score] at he
  omega

/-- The groups touched by a given set of edges. -/
def touched (F : GroupFamily E) (t : Finset E) : GroupFamily E :=
  F.filter fun g => ¬Disjoint t (support g)

theorem disjoint_untouched (F : GroupFamily E) (t : Finset E) :
    Disjoint t (occupied (F \ touched F t)) := by
  refine (disjoint_biUnion_right _ _ _).mpr fun g hg => ?_
  obtain ⟨hm, hnt⟩ := mem_sdiff.mp hg
  by_contra h
  exact hnt (mem_filter.mpr ⟨hm, h⟩)

/-- Different touched groups account for different occupied edges. -/
theorem IsFeasible.card_touched (h : IsFeasible H F) (t : Finset E) :
    (touched F t).card ≤ (t ∩ occupied F).card := by
  have hmeet (g : touched F t) : ∃ e ∈ t, e ∈ support g.val :=
    not_disjoint_iff.mp (mem_filter.mp g.property).2
  let f (g : touched F t) : ↥(t ∩ occupied F) :=
    ⟨(hmeet g).choose, mem_inter.mpr ⟨(hmeet g).choose_spec.1,
      support_subset_occupied (mem_filter.mp g.property).1 (hmeet g).choose_spec.2⟩⟩
  have hinj : Function.Injective f := by
    intro g g' heq
    apply Subtype.ext
    by_contra hne
    have hd := h.disjoint (mem_filter.mp g.property).1 (mem_filter.mp g'.property).1 hne
    have he : (f g).val ∈ support g.val := (hmeet g).choose_spec.2
    rw [heq] at he
    exact disjoint_left.mp hd he (hmeet g').choose_spec.2
  simpa using Fintype.card_le_of_injective f hinj

/-- If at most two edges of a triangle are occupied, one group meets it on
every page. Otherwise that triangle could be inserted at a cost of at most two. -/
theorem IsOptimal.meets_all_pages (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ H) (hle : (t ∩ occupied F).card ≤ 2) :
    ∃ g ∈ F, ∀ u ∈ g, ¬Disjoint t u := by
  by_contra! hav
  have hsub : touched F t ⊆ F := filter_subset _ _
  have hlo := h.three_books h3 ht hsub (disjoint_untouched F t) (fun g hg => hav g (hsub hg))
  have hhi : (books (touched F t)).card ≤ 2 :=
    (card_filter_le _ _).trans ((h.feasible.card_touched t).trans hle)
  omega

/-- A triangle meeting the occupied set in exactly one edge meets a book
on its base. This excludes both a lone single edge and a lone spoke. -/
theorem IsOptimal.only_base (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ H) {e : E} (he : t ∩ occupied F = {e}) :
    ∃ u v, {u, v} ∈ F ∧ u ≠ v ∧ u ∩ v = {e} := by
  obtain ⟨g, hg, hall⟩ := h.meets_all_pages h3 ht (by simp [he])
  have hinter (u) (hu : u ∈ g) : t ∩ u = {e} := by
    have hsub : u ⊆ occupied F :=
      Subset.trans (subset_support hu) (support_subset_occupied hg)
    obtain ⟨a, ha, ha'⟩ := not_disjoint_iff.mp (hall u hu)
    have haE : a = e := mem_singleton.mp (he ▸ mem_inter.mpr ⟨ha, hsub ha'⟩)
    refine eq_singleton_iff_unique_mem.mpr ⟨haE ▸ mem_inter.mpr ⟨ha, ha'⟩, ?_⟩
    exact fun a ha => mem_singleton.mp (he ▸ inter_subset_inter (Subset.refl t) hsub ha)
  rcases h.feasible.valid g hg with ⟨u, _, rfl⟩ | ⟨u, _, v, _, hne, hcard, rfl⟩
  · have hu := hinter u (mem_singleton_self _)
    have hno := h.no_attachment h3 ht hg (by simp [hu])
    obtain ⟨a, hat, ha⟩ := not_disjoint_iff.mp hno
    have hsub : a ∈ occupied F := by
      obtain ⟨g, hg', hga⟩ := mem_biUnion.mp ha
      exact support_subset_occupied (mem_sdiff.mp hg').1 hga
    have hau : a ∈ u := (mem_inter.mp (show a ∈ t ∩ u by
      rw [hu, ← he]; exact mem_inter.mpr ⟨hat, hsub⟩)).2
    have hd := h.feasible.disjoint_rest hg
    rw [support_singleton] at hd
    exact False.elim (disjoint_left.mp hd hau ha)
  · have hmem (w) (hw : w ∈ ({u, v} : PageGroup E)) : e ∈ w :=
      (mem_inter.mp (show e ∈ t ∩ w by rw [hinter w hw]; simp)).2
    refine ⟨u, v, hg, hne, Eq.symm (eq_of_subset_of_card_le ?_ (by simp [hcard]))⟩
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hmem u (by simp), hmem v (by simp)⟩)

/-- A triangle avoiding the bases uses at least two occupied edges. -/
theorem IsOptimal.two_occupied (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ H)
    (hbase : ∀ u v, {u, v} ∈ F → u ≠ v → Disjoint t (u ∩ v)) :
    2 ≤ (t ∩ occupied F).card := by
  by_contra! hlt
  obtain ⟨e, he, he'⟩ := h.occupied_cover h3 _ ht
  have heq : t ∩ occupied F = {e} :=
    eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨he, he'⟩, fun a ha =>
      card_le_one.mp (by omega : (t ∩ occupied F).card ≤ 1) a ha e (mem_inter.mpr ⟨he, he'⟩)⟩
  obtain ⟨u, v, hg, hne, hb⟩ := h.only_base h3 ht heq
  exact disjoint_left.mp (hbase u v hg hne) he (by simp [hb])

end Tuza
