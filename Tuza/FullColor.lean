import Tuza.Released
import Tuza.NormalCost

/-!
# Full coloring on normalized blocks

One ordinary source is released for each distinct input. The red block
edges are precisely the noninputs. We verify the initial count in the cut
budget and reduce the triangles requiring correction to red contacts.
-/

namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {O B : GroupFamily (Sym2 V)} {g : PageGroup (Sym2 V)} {T : Finset (Sym2 V)}
  {e : Sym2 V}

namespace NormalBlocks
variable (N : NormalBlocks G O B)
include N

theorem extras (hn : Nonempty V) :
    ∃ extra : PageGroup (Sym2 V) → Sym2 V,
      (∀ i ∈ B, extra i ∈ closings G i ∧ extra i ∉ occupied (B ∪ O)) ∧
      Set.InjOn extra ↑B ∧
      B.image extra = supplement G (B ∪ O) \ occupied (B ∪ O) := by
  classical
  obtain ⟨v⟩ := hn
  let extra (i : PageGroup (Sym2 V)) := if hi : i ∈ B then (N.closing i hi).choose else s(v,v)
  have hx (i) (hi : i ∈ B) : extra i ∈ closings G i := by
    simpa [extra,hi] using (N.closing _ hi).choose_spec
  have hb (i) (hi : i ∈ B) : extra i ∈ blockSet G i := mem_union_left _ (hx _ hi)
  have hout (i) (hi : i ∈ B) : extra i ∉ occupied (B ∪ O) := by
    intro he
    obtain ⟨j,hj,hej⟩ := mem_biUnion.mp he
    rcases mem_union.mp hj with hm | hm
    · by_cases heq : i = j
      · subst j
        exact (mem_closings.mp (hx i hi)).2.1 hej
      · exact disjoint_left.mp (N.distinct hi hm heq) (hb i hi) (mem_union_right _ hej)
    · exact disjoint_left.mp N.separate (mem_biUnion.mpr ⟨i,hi,hb i hi⟩)
        (support_subset_occupied hm hej)
  refine ⟨extra,fun i hi => ⟨hx _ hi,hout _ hi⟩,?_,?_⟩
  · intro i hi j hj heq
    by_contra hne
    exact disjoint_left.mp (N.distinct hi hj hne) (hb _ hi) (heq ▸ hb _ hj)
  · ext d
    constructor
    · intro hd
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
      have hbook : i ∈ books B := by rwa [N.book]
      have hbi : i ∈ books (B ∪ O) :=
        mem_filter.mpr ⟨mem_union_left _ hi,(mem_filter.mp hbook).2⟩
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hbi,hx i hi⟩,
        fun hm => hout i hi (core_subset _ hm)⟩,hout i hi⟩
    · intro hd
      obtain ⟨hd', hno⟩ := mem_sdiff.mp hd
      have hmem : d ∈ extended G (B ∪ O) := mem_union_right _ hd'
      rw [N.all_edges] at hmem
      rcases mem_union.mp hmem with hb | ho
      · obtain ⟨i,hi,hei⟩ := mem_biUnion.mp hb
        have hbook : i ∈ books B := by rwa [N.book]
        have hv := N.optimal.feasible.valid _ (mem_union_left _ hi)
        rw [hv.blockSet_eq (mem_filter.mp hbook).2 (hx _ hi)] at hei
        exact mem_image.mpr ⟨i,hi,((mem_insert.mp hei).resolve_right fun he =>
          hno (support_subset_occupied (mem_union_left _ hi) he)).symm⟩
      · exact False.elim (hno (occupied_mono subset_union_right ho))

/-- The normalized full coloring with every input selected. -/
theorem full_plan (hn : Nonempty V) :
    ∃ C : ColorPlan G (B ∪ O), C.B = B ∧
      C.marks = B.biUnion (blockSet G) \ supplement G O ∧
      ∃ source : Sym2 V → PageGroup (Sym2 V), Set.InjOn source ↑(supplement G O) ∧
        (∀ e ∈ supplement G O, source e ∈ books O ∧ e ∈ closings G (source e)) ∧
        C.release = (supplement G O).image source := by
  obtain ⟨extra,hcl,hinj,hcov⟩ := N.extras hn
  obtain ⟨source,hsi,hsel,_⟩ := N.input_sources
  let marks := B.biUnion (blockSet G) \ supplement G O
  let J := (supplement G O).image source
  have hJ : J ⊆ books ((B ∪ O) \ B) := by
    rw [N.ordinary_eq]
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (hsel e he).1
  have hinput : ∀ g ∈ J, ∃ d ∈ closings G g, d ∉ core ((B ∪ O) \ B) := by
    rw [N.ordinary_eq]
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact ⟨e,(hsel e he).2,(mem_sdiff.mp he).2⟩
  have hm : ∀ e ∈ marks, ∃ i ∈ B, e ∈ insert (extra i) (support i) := by
    intro e he
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
    have hv := N.optimal.feasible.valid _ (mem_union_left _ hi)
    exact ⟨i,hi,by rw [← hv.blockSet_eq (mem_filter.mp (N.blocks_sub hi)).2
      (hcl i hi).1];exact hei⟩
  have hdis : ∀ g ∈ books ((B ∪ O) \ B), Disjoint marks (closings G g) := by
    rw [N.ordinary_eq]
    intro g hg
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨hmem,hn⟩ := mem_sdiff.mp he
    exact hn (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨g,hg,he'⟩,
      fun hh => disjoint_left.mp N.separate hmem (core_subset O hh)⟩)
  exact ⟨⟨B,extra,N.blocks_sub,hcl,hinj,hcov,J,hJ,hinput,marks,hm,hdis⟩,
    rfl,rfl,source,hsi,hsel,rfl⟩

end NormalBlocks

namespace NormalBlocks
variable (N : NormalBlocks G O B)
include N

theorem compulsory_size (C : ColorPlan G (B ∪ O)) (hb : C.B = B) :
    C.compulsory.card + C.release.card = (books O).card := by
  have hs : C.release ⊆ books O := by
    have := C.ordinary
    rwa [hb,N.ordinary_eq] at this
  let J := books O \ C.release
  have hj : J ⊆ books O := sdiff_subset
  have hbook : books J = J := filter_eq_self.mpr fun _ hg => (mem_filter.mp (hj hg)).2
  have hfe : IsFeasible (triangles G) J := N.optimal.feasible.mono
    (Subset.trans (Subset.trans hj (filter_subset _ _)) subset_union_right)
  have hc := hfe.card_bases (triangles_triple G)
  unfold bases at hc
  rw [hbook] at hc
  have he : C.compulsory = core J := by rw [ColorPlan.compulsory,hb,N.ordinary_eq];rfl
  rw [he,hc]
  exact card_sdiff_add_card_eq_card hs

/-- Count the compulsory bases and blue edges after an arbitrary selection
of releases. An input selected for release replaces one compulsory base
by a half-edge payment. -/
theorem released_count (C : ColorPlan G (B ∪ O)) (hb : C.B = B) :
    2 * C.compulsory.card + C.blue.card + C.release.card + 6 * B.card =
    3 * ((B ∪ O).card - (books (B ∪ O)).card) + 6 * (books (B ∪ O)).card := by
  have hc := N.compulsory_size C hb
  have hsub : C.compulsory ⊆ occupied O := by
    intro e he
    unfold ColorPlan.compulsory at he
    rw [hb,N.ordinary_eq] at he
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
    exact support_subset_occupied (mem_filter.mp (mem_sdiff.mp hi).1).1 (fixed_subset i hei)
  have he : C.blue.card + C.compulsory.card = (occupied O).card := by
    rw [ColorPlan.blue,hb,N.ordinary_eq,card_sdiff_add_card_eq_card hsub]
  have ho := (N.optimal.feasible.mono (show O ⊆ B ∪ O from subset_union_right)).card_occupied
    (triangles_triple G)
  have hbooks : books (B ∪ O) = B ∪ books O := by
    have hN := N.book
    unfold books at hN ⊢
    rw [filter_union,hN]
  have hdis : Disjoint B (books O) := N.apart.mono_right (filter_subset _ _)
  rw [hbooks,card_union_of_disjoint N.apart,card_union_of_disjoint hdis]
  have hh : (books O).card ≤ O.card := card_filter_le _ _
  omega

/-- The half-edge budget for the full coloring. -/
theorem full_count (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hj : C.release.card = (supplement G O).card) :
    2 * C.compulsory.card + C.blue.card + (ordinaryInputs G O).card +
      (∑ i ∈ B, (blockInputs G O i).card) + 6 * B.card =
    3 * ((B ∪ O).card - (books (B ∪ O)).card) + 6 * (books (B ∪ O)).card := by
  have := N.released_count C hb
  have := N.input_count
  omega

/-- Every remaining triangle either lies on the paid edge set or is a red
contact between two distinct ordinary groups. No single-end selection
or contact payments are included in this statement. -/
theorem full_pattern (C : ColorPlan G (B ∪ O)) (hb : C.B = B)
    (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (ht : T ∈ triangles G) :
    ¬Disjoint T C.compulsory ∨
      (∃ i ∈ B, T ⊆ blockSet G i) ∨
      T ⊆ C.blue ∪ B.biUnion (blockInputs G O) ∨ C.Contact T := by
  by_cases hc : Disjoint T C.compulsory
  case neg => exact .inl hc
  right
  by_cases hf : ∃ i ∈ B, T ⊆ blockSet G i
  · exact .inl hf
  right
  have hn : C.Nonface T := by
    intro i hi hit
    have hiB : i ∈ B := hb ▸ hi
    have hv := N.optimal.feasible.valid _ (mem_union_left _ hiB)
    refine hf ⟨i,hiB,?_⟩
    rw [hv.blockSet_eq (mem_filter.mp (C.sub hi)).2 (C.closes _ hi).1]
    exact hit
  by_cases hsub : T ⊆ C.blue ∪ B.biUnion (blockInputs G O)
  · exact .inl hsub
  obtain ⟨r,hr,hro⟩ := not_subset.mp hsub
  refine .inr ((C.external_triangle N.optimal ht hn hc).2 r hr ?_)
  by_cases he : r ∈ extended G (B ∪ O)
  case neg => exact .inl he
  rw [N.all_edges] at he
  rcases mem_union.mp he with hblk | ho
  · right
    rw [hm]
    refine mem_sdiff.mpr ⟨hblk, ?_⟩
    intro hi
    obtain ⟨i,hbi,hri⟩ := mem_biUnion.mp hblk
    exact hro (mem_union_right _ (mem_biUnion.mpr ⟨i,hbi,mem_inter.mpr ⟨hi,hri⟩⟩))
  · have hrest : r ∈ occupied ((B ∪ O) \ C.B) := by rw [hb,N.ordinary_eq]; exact ho
    exact False.elim (hro (mem_union_left _ (mem_sdiff.mpr
      ⟨hrest,disjoint_left.mp hc hr⟩)))

/-- A fully chosen source family, marks, exact count and triangle pattern. -/
theorem full_coloring (hn : Nonempty V) :
    ∃ C : ColorPlan G (B ∪ O), C.B = B ∧
      C.marks = B.biUnion (blockSet G) \ supplement G O ∧
      C.release.card = (supplement G O).card ∧
      2 * C.compulsory.card + C.blue.card + (ordinaryInputs G O).card +
        (∑ i ∈ B, (blockInputs G O i).card) + 6 * B.card =
        3 * ((B ∪ O).card - (books (B ∪ O)).card) + 6 * (books (B ∪ O)).card ∧
      ∀ T ∈ triangles G, ¬Disjoint T C.compulsory ∨
        (∃ i ∈ B, T ⊆ blockSet G i) ∨
        T ⊆ C.blue ∪ B.biUnion (blockInputs G O) ∨ C.Contact T := by
  obtain ⟨C,hb,hm,source,hi,_,he⟩ := N.full_plan hn
  have hc : C.release.card = (supplement G O).card :=
    (congrArg card he).trans (card_image_of_injOn hi)
  exact ⟨C,hb,hm,hc,N.full_count C hb hc,fun _ ht => N.full_pattern C hb hm ht⟩

end NormalBlocks
end Tuza
