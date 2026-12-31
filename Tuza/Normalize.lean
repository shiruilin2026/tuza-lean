import Tuza.Blocks
import Tuza.Rotate

/-!
# Normalizing blocks at ordinary inputs (§3)

Reorient each block with any inputs to put one of them in the core.
Distinct such blocks contribute distinct inputs to the core. The uncovered
closings are bounded by all selected inputs plus the number of empty blocks.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F B : GroupFamily (Sym2 V)} {g : PageGroup (Sym2 V)} {e r : Sym2 V}
  {extra : PageGroup (Sym2 V) → Sym2 V}

private theorem block_vertices (h : ValidGroup (triangles G) g) (hg : g.card = 2)
    (he : e ∈ closings G g) :
    ∃ K : Finset V, K.card = 4 ∧
      ∀ x y, s(x,y) ∈ insert e (support g) ↔ x ∈ K ∧ y ∈ K ∧ x ≠ y := by
  obtain ⟨a,b,c,d,rfl,hcd,_⟩ := h.shape hg
  obtain ⟨hab,hbc,hca⟩ := tri_distinct (h.subset (by simp : tri a b c ∈ _))
  obtain ⟨_,hbd,hda⟩ := tri_distinct (h.subset (by simp : tri a b d ∈ _))
  obtain rfl := mem_singleton.mp (closing_subset G a b c d he)
  refine ⟨{a,b,c,d}, by simp [card_insert_of_notMem,hab,hbc,hca.symm,hbd,hda.symm,hcd],?_⟩
  intro x y
  constructor
  · intro hm
    have hn := (show G.Adj x y from h.block_edge he hm).ne
    have ho (z) (hz : z ∈ s(x,y)) : OnGroup {tri a b c,tri a b d} z := by
      rcases mem_insert.mp hm with heq | hs
      · exact (mem_closings.mp he).2.2 _ (heq ▸ hz)
      · exact ⟨_,hs,hz⟩
    simpa using And.intro (on_pair.mp (ho x (by simp)))
      (And.intro (on_pair.mp (ho y (by simp))) hn)
  · simp only [mem_insert,mem_singleton,support_pair,mem_union,Sym2.eq_iff]
    have h₁ := @edge_of_endpoints V _ a b c x y
    have h₂ := @edge_of_endpoints V _ a b d x y
    grind only

/-- A designated edge of a completed block can be made the new base. -/
theorem ValidGroup.orient_base (h : ValidGroup (triangles G) g) (hg : g.card = 2)
    (he : e ∈ closings G g) (hr : r ∈ insert e (support g)) :
    ∃ i a, ValidGroup (triangles G) i ∧ i.card = 2 ∧ a ∈ closings G i ∧
      insert a (support i) = insert e (support g) ∧ r ∈ fixedEdges i := by
  induction r using Sym2.ind with | h x y =>
  obtain ⟨K,hK,hmem⟩ := block_vertices h hg he
  obtain ⟨hx,hy,hxy⟩ := (hmem x y).mp hr
  have hs : ({x,y} : Finset V) ⊆ K := insert_subset hx (singleton_subset_iff.mpr hy)
  have hc : (K \ {x,y}).card = 2 := by rw [card_sdiff_of_subset hs,hK,card_pair hxy]
  obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp hc
  have ha : a ∈ K \ {x,y} := by simp [heq]
  have hb : b ∈ K \ {x,y} := by simp [heq]
  have page (z) (hz : z ∈ K \ {x,y}) :
      tri x y z ∈ triangles G ∧ tri x y z ⊆ insert e (support g) := by
    obtain ⟨hzK,hz'⟩ := mem_sdiff.mp hz
    have hyz := (hmem y z).mpr ⟨hy,hzK,fun heq => hz' (by simp [heq])⟩
    have hzx := (hmem z x).mpr ⟨hzK,hx,fun heq => hz' (by simp [heq])⟩
    exact ⟨triangle_mem G (h.block_edge he hr) (h.block_edge he hyz) (h.block_edge he hzx),
      insert_subset hr (insert_subset hyz (singleton_subset_iff.mpr hzx))⟩
  obtain ⟨hat,has⟩ := page a ha
  obtain ⟨hbt,hbs⟩ := page b hb
  have hbase : tri x y a ∩ tri x y b = {s(x,y)} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨by simp [tri],?_⟩
    intro i hi
    obtain ⟨hia,hib⟩ := mem_inter.mp hi
    have hnot : a ∉ i := by
      intro hm
      have han := (mem_sdiff.mp ha).2
      rcases endpoint_of_tri hib hm with h1 | h1 | h1
      · exact han (by simp [h1])
      · exact han (by simp [h1])
      · exact hab h1
    simp only [tri,mem_insert,mem_singleton] at hia
    rcases hia with rfl | rfl | rfl
    · rfl
    · exact False.elim (hnot (by simp))
    · exact False.elim (hnot (by simp))
  have hne : tri x y a ≠ tri x y b := by
    intro heq'
    rw [heq',inter_self] at hbase
    have := triangles_triple G _ hbt
    simp [hbase] at this
  have hi : ValidGroup (triangles G) {tri x y a, tri x y b} :=
    Or.inr ⟨_,hat,_,hbt,hne,card_eq_one.mpr ⟨_,hbase⟩,rfl⟩
  have hab' := (hmem a b).mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,hab⟩
  have hcl := pair_closing_mem hat hbt (h.block_edge he hab')
  refine ⟨_,_,hi,card_pair hne,hcl,?_,by rw [fixed_pair,hbase]; simp⟩
  apply eq_of_subset_of_card_le
  · rw [support_pair]
    exact insert_subset hab' (union_subset has hbs)
  · rw [h.block_size hg he,hi.block_size (card_pair hne) hcl]

/-- All six edges of a block. -/
noncomputable def blockSet (G : SimpleGraph V) (g : PageGroup (Sym2 V)) :=
  closings G g ∪ support g

theorem ValidGroup.blockSet_eq (h : ValidGroup (triangles G) g) (hg : g.card = 2)
    (he : e ∈ closings G g) : blockSet G g = insert e (support g) := by
  have hc : closings G g = {e} :=
    eq_singleton_iff_unique_mem.mpr ⟨he,fun _ ha => card_le_one.mp (h.closings_card hg) _ ha _ he⟩
  simp [blockSet,hc]

/-- The ordinary groups are the singles and books outside the chosen blocks.
Their supplement is the set of distinct inputs, with no multiplicities. -/
structure NormalBlocks (G : SimpleGraph V) (O B : GroupFamily (Sym2 V)) : Prop where
  optimal : IsOptimal (triangles G) (B ∪ O)
  book : books B = B
  apart : Disjoint B O
  separate : Disjoint (B.biUnion (blockSet G)) (occupied O)
  distinct : (B : Set (PageGroup (Sym2 V))).PairwiseDisjoint (blockSet G)
  closing : ∀ g ∈ B, (closings G g).Nonempty
  all_edges : extended G (B ∪ O) = B.biUnion (blockSet G) ∪ occupied O
  based : ∀ g ∈ B, ¬Disjoint (blockSet G g) (supplement G O) →
    ∃ r ∈ fixedEdges g, r ∈ supplement G O

private theorem extended_union (G : SimpleGraph V) (O B : GroupFamily (Sym2 V))
    (hb : books B = B) :
    extended G (B ∪ O) = B.biUnion (blockSet G) ∪ extended G O := by
  have aux (F : GroupFamily (Sym2 V)) :
      extended G F = occupied F ∪ (books F).biUnion (closings G) := by
    ext i
    simp only [extended,supplement,mem_union,mem_sdiff]
    have h := @core_subset (Sym2 V) _ F i
    tauto
  have hb' : books (B ∪ O) = B ∪ books O := by
    unfold books at *
    rw [filter_union,hb]
  rw [aux,aux,hb',union_biUnion]
  unfold occupied blockSet
  rw [union_biUnion]
  ext e
  simp only [mem_union,mem_biUnion]
  constructor
  · rintro ((⟨g,hg,he⟩|ho)|(⟨g,hg,he⟩|ho))
    · exact .inl ⟨g,hg,.inr he⟩
    · exact .inr (.inl ho)
    · exact .inl ⟨g,hg,.inl he⟩
    · exact .inr (.inr ho)
  · rintro (⟨g,hg,he|he⟩|ho|ho)
    · exact .inr (.inl ⟨g,hg,he⟩)
    · exact .inl (.inl ⟨g,hg,he⟩)
    · exact .inl (.inr ho)
    · exact .inr (.inr ho)

/-- Simultaneously normalize all selected blocks without changing their
completed edge sets, the set of ordinary groups, or the optimum. -/
theorem IsOptimal.normalize_blocks (h : IsOptimal (triangles G) F)
    (hb : B ⊆ books F)
    (hex : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (hi : Set.InjOn extra ↑B) (hall : B.image extra = supplement G F \ occupied F) :
    ∃ f : PageGroup (Sym2 V) → PageGroup (Sym2 V), Set.InjOn f ↑B ∧
      (∀ g ∈ B, blockSet G (f g) = blockSet G g) ∧
      NormalBlocks G (F \ B) (B.image f) ∧
      extended G (B.image f ∪ (F \ B)) = extended G F ∧
      (B.image f ∪ (F \ B)).card = F.card := by
  classical
  let O := F \ B
  let J := supplement G O
  have hs : B ⊆ F := Subset.trans hb (filter_subset _ _)
  have h3 := triangles_triple G
  have old (g) (hg : g ∈ B) : blockSet G g = insert (extra g) (support g) :=
    (h.feasible.valid _ (hs hg)).blockSet_eq (mem_filter.mp (hb hg)).2 (hex _ hg).1
  have hd : (B : Set (PageGroup (Sym2 V))).PairwiseDisjoint (blockSet G) := by
    intro i hi' j hj hne
    change Disjoint (blockSet G i) (blockSet G j)
    rw [old _ hi',old _ hj]
    exact h.feasible.blocks_disjoint hb hex hi hi' hj hne
  have hout : Disjoint (B.biUnion (blockSet G)) (occupied O) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun g hg => ?_
    rw [old _ hg,disjoint_insert_left]
    refine ⟨?_,(h.feasible.disjoint_parts hs).mono_left (support_subset_occupied hg)⟩
    intro he
    obtain ⟨i,hi',hei⟩ := mem_biUnion.mp he
    exact (hex g hg).2 (support_subset_occupied (mem_sdiff.mp hi').1 hei)
  have localChoice (g) (hg : g ∈ B) : ∃ i, ValidGroup (triangles G) i ∧ i.card = 2 ∧
      (closings G i).Nonempty ∧ blockSet G i = blockSet G g ∧
      (¬Disjoint (blockSet G i) J → ∃ r ∈ fixedEdges i, r ∈ J) := by
    have hv := h.feasible.valid g (hs hg)
    have hc := (mem_filter.mp (hb hg)).2
    by_cases hd' : Disjoint (blockSet G g) J
    · exact ⟨g,hv,hc,⟨_,(hex _ hg).1⟩,rfl,fun hn' => False.elim (hn' hd')⟩
    obtain ⟨r,hr,hrj⟩ := not_disjoint_iff.mp hd'
    rw [old _ hg] at hr
    obtain ⟨i,a,hv',hc',ha,heq,hfix⟩ := hv.orient_base hc (hex _ hg).1 hr
    exact ⟨i,hv',hc',⟨a,ha⟩,by rw [hv'.blockSet_eq hc' ha,heq,old _ hg],fun _ => ⟨r,hfix,hrj⟩⟩
  choose! f hv hc hcl heq hfix using localChoice
  have hsub (g) (hg : g ∈ B) : support (f g) ⊆ blockSet G g := by
    rw [← heq _ hg]
    exact subset_union_right
  have hinj : Set.InjOn f ↑B := by
    intro i hi' j hj h
    by_contra hne
    obtain ⟨a,ha⟩ := (hv i hi').support_nonempty h3
    exact disjoint_left.mp (hd hi' hj hne) (hsub i hi' ha) (hsub j hj (h ▸ ha))
  have hnewDis : (B.image f : Set (PageGroup (Sym2 V))).PairwiseDisjoint (blockSet G) := by
    intro i hi' j hj hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi'
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hj
    change Disjoint (blockSet G (f a)) (blockSet G (f b))
    rw [heq _ ha,heq _ hb']
    exact hd ha hb' (fun hh => hne (congrArg f hh))
  have hnew : IsFeasible (triangles G) (B.image f) := by
    constructor
    · intro i hi'
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hi'
      exact hv g hg
    · intro i hi' j hj hne
      exact (hnewDis hi' hj hne).mono subset_union_right subset_union_right
  have he : (B.image f).biUnion (blockSet G) = B.biUnion (blockSet G) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi',hai⟩ := mem_biUnion.mp ha
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hi'
      exact mem_biUnion.mpr ⟨g,hg,heq g hg ▸ hai⟩
    · intro ha
      obtain ⟨g,hg,hag⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem f hg,by rwa [heq _ hg]⟩
  have ho : Disjoint (occupied (B.image f)) (occupied O) := by
    rw [← he] at hout
    refine hout.mono_left ?_
    intro a ha
    obtain ⟨g,hg,hag⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨g,hg,mem_union_right _ hag⟩
  have hold : books B = B := filter_eq_self.mpr fun _ hg => (mem_filter.mp (hb hg)).2
  have hbooks : books (B.image f) = B.image f := by
    refine filter_eq_self.mpr fun i hi' => ?_
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hi'
    exact hc _ hg
  have hcard := card_image_of_injOn hinj
  have hscore : score (B.image f) = score B := by rw [score,score,hbooks,hold,hcard]
  have hopt := h.exchange_optimal h3 hs hnew ho hscore hcard
  have hdis := hnew.disjoint_of_occupied h3 ho
  have hext : extended G (B.image f ∪ O) = extended G F := by
    rw [extended_union G O _ hbooks,he,← extended_union G O B hold,union_sdiff_of_subset hs]
  refine ⟨f,hinj,heq,⟨hopt,hbooks,hdis,by rwa [he],hnewDis,?_,?_,?_⟩,hext,?_⟩
  · intro i hi'
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hi'
    exact hcl _ hg
  · rw [hext,he]
    have hu : occupied F = occupied B ∪ occupied O := by
      unfold occupied
      rw [← union_biUnion,union_sdiff_of_subset hs]
    have hext' : extended G F = occupied F ∪ B.image extra := by
      rw [hall]
      ext a
      simp only [extended,mem_union,mem_sdiff]
      tauto
    rw [hext',hu]
    ext a
    have hic : a ∈ B.biUnion (blockSet G) ↔ a ∈ B.image extra ∨ a ∈ occupied B := by
      simp only [mem_biUnion,mem_image,occupied]
      constructor
      · rintro ⟨g,hg,hag⟩
        rw [old _ hg,mem_insert] at hag
        exact hag.elim (fun hh => .inl ⟨g,hg,hh.symm⟩) (fun hh => .inr ⟨g,hg,hh⟩)
      · rintro (⟨g,hg,rfl⟩|⟨g,hg,hag⟩)
        · exact ⟨g,hg,by simp [old _ hg]⟩
        · exact ⟨g,hg,by simp [old _ hg,hag]⟩
    simp only [mem_union,hic]
    tauto
  · intro i hi'
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hi'
    exact hfix _ hg
  · rw [card_union_of_disjoint hdis,hcard,← card_union_of_disjoint disjoint_sdiff,
      union_sdiff_of_subset hs]

variable {O : GroupFamily (Sym2 V)}

/-- Inputs on ordinary books. The ordinary core removes all single edges
and bases, so the intersection picks out exactly spokes. -/
noncomputable def ordinaryInputs (G : SimpleGraph V) (O : GroupFamily (Sym2 V)) :=
  supplement G O ∩ occupied O

noncomputable def blockInputs (G : SimpleGraph V) (O : GroupFamily (Sym2 V))
    (g : PageGroup (Sym2 V)) := supplement G O ∩ blockSet G g

noncomputable def inputless (G : SimpleGraph V) (O B : GroupFamily (Sym2 V)) :=
  B.filter fun g => Disjoint (blockSet G g) (supplement G O)

namespace NormalBlocks

variable (N : NormalBlocks G O B)

include N in
theorem ordinary_target (he : e ∈ ordinaryInputs G O) :
    ∃ g ∈ books O, e ∈ support g \ fixedEdges g := by
  obtain ⟨hj,ho⟩ := mem_inter.mp he
  obtain ⟨g,hg,heg⟩ := mem_biUnion.mp ho
  have hnc : e ∉ fixedEdges g := fun hh =>
    (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨g,hg,hh⟩)
  refine ⟨g,mem_filter.mpr ⟨hg,?_⟩,mem_sdiff.mpr ⟨heg,hnc⟩⟩
  rcases N.optimal.feasible.valid _ (mem_union_right _ hg) with ⟨t,_,rfl⟩ | ⟨t,_,u,_,hne,_,rfl⟩
  · exact False.elim (hnc (by simpa using heg))
  · exact card_pair hne

include N in
theorem input_count :
    (supplement G O).card = (ordinaryInputs G O).card + ∑ g ∈ B, (blockInputs G O g).card := by
  have hd : (B : Set (PageGroup (Sym2 V))).PairwiseDisjoint (blockInputs G O) := by
    intro i hi j hj hne
    exact (N.distinct hi hj hne).mono inter_subset_right inter_subset_right
  have hs : B.biUnion (blockInputs G O) ⊆ B.biUnion (blockSet G) := by
    intro a ha
    obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hai).2⟩
  have hsep : Disjoint (ordinaryInputs G O) (B.biUnion (blockInputs G O)) :=
    N.separate.symm.mono inter_subset_right hs
  have heq : supplement G O = ordinaryInputs G O ∪ B.biUnion (blockInputs G O) := by
    ext a
    constructor
    · intro ha
      have hh : a ∈ extended G (B ∪ O) := by
        rw [extended_union G O B N.book]
        exact mem_union_right _ (mem_union_right _ ha)
      rw [N.all_edges] at hh
      rcases mem_union.mp hh with hm | hm
      · obtain ⟨g,hg,hag⟩ := mem_biUnion.mp hm
        exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨ha,hag⟩⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨ha,hm⟩)
    · intro ha
      rcases mem_union.mp ha with ho | hb
      · exact (mem_inter.mp ho).1
      · obtain ⟨_,_,hai⟩ := mem_biUnion.mp hb
        exact (mem_inter.mp hai).1
  rw [heq,card_union_of_disjoint hsep,card_biUnion hd]

include N in
theorem input_sources :
    ∃ source : Sym2 V → PageGroup (Sym2 V), Set.InjOn source ↑(supplement G O) ∧
      (∀ e ∈ supplement G O, source e ∈ books O ∧ e ∈ closings G (source e)) ∧
      (bases ((supplement G O).image source)).card = (supplement G O).card := by
  have hO := N.optimal.feasible.mono (show O ⊆ B ∪ O from subset_union_right)
  have hex (e) (he : e ∈ supplement G O) : ∃ g ∈ books O, e ∈ closings G g :=
    mem_biUnion.mp (mem_sdiff.mp he).1
  choose! source hs hc using hex
  have hi : Set.InjOn source ↑(supplement G O) := by
    intro e he f hf heq
    obtain ⟨hg,hg'⟩ := mem_filter.mp (hs _ he)
    exact card_le_one.mp ((hO.valid _ hg).closings_card hg') _ (hc _ he) _
      (by rw [heq]; exact hc _ hf)
  have hsub : (supplement G O).image source ⊆ books O := by
    intro i hi'
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi'
    exact hs _ he
  have hb : books ((supplement G O).image source) = (supplement G O).image source :=
    filter_eq_self.mpr fun _ hg => (mem_filter.mp (hsub hg)).2
  refine ⟨source,hi,fun e he => ⟨hs e he,hc e he⟩,?_⟩
  rw [(hO.mono (Subset.trans hsub (filter_subset _ _))).card_bases (triangles_triple G),
    hb,card_image_of_injOn hi]

include N in
theorem based_count :
    (B \ inputless G O B).card ≤ (supplement G O ∩ core B).card := by
  let A := B \ inputless G O B
  have hb (i : A) := (mem_sdiff.mp i.property).1
  have hsel (i : A) := N.based i.val (hb i)
    (fun hd => (mem_sdiff.mp i.property).2 (mem_filter.mpr ⟨hb i,hd⟩))
  let a (i : A) := (hsel i).choose
  have ha (i : A) : a i ∈ fixedEdges i.val ∧ a i ∈ supplement G O := (hsel i).choose_spec
  have hinj : Set.InjOn a ↑A.attach := by
    intro i _ j _ hij
    apply Subtype.ext
    by_contra hne
    have hi := N.optimal.feasible.disjoint (mem_union_left O (hb i))
      (mem_union_left O (hb j)) hne
    exact disjoint_left.mp hi (fixed_subset _ (ha i).1)
      (by rw [hij]; exact fixed_subset _ (ha j).1)
  have hs : A.attach.image a ⊆ supplement G O ∩ core B := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact mem_inter.mpr ⟨(ha i).2,mem_biUnion.mpr ⟨_,hb i,(ha i).1⟩⟩
  simpa only [card_image_of_injOn hinj,card_attach,A] using card_le_card hs

include N in
/-- The normalized supplement costs at most one per distinct ordinary
input, plus one per block with no input. -/
theorem supplement_bound :
    (supplement G (B ∪ O)).card ≤ (supplement G O).card + (inputless G O B).card := by
  have hs : supplement G (B ∪ O) ⊆ supplement G B ∪ (supplement G O \ core B) := by
    intro e he
    obtain ⟨hcl,hn⟩ := mem_sdiff.mp he
    unfold books at hcl
    rw [filter_union,union_biUnion] at hcl
    unfold core at hn
    rw [union_biUnion,mem_union,not_or] at hn
    rcases mem_union.mp hcl with he | he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hn.1⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hn.2⟩,hn.1⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := (N.optimal.feasible.mono (show B ⊆ B ∪ O from subset_union_left)).supplement_card
  rw [N.book] at h2
  have h3 := card_sdiff_add_card_eq_card (show inputless G O B ⊆ B from filter_subset _ _)
  have h4 := card_sdiff_add_card_inter (supplement G O) (core B)
  have h5 := N.based_count
  omega

include N in
theorem supplement_bound_by_targets :
    (supplement G (B ∪ O)).card ≤ (ordinaryInputs G O).card +
      (∑ g ∈ B, (blockInputs G O g).card) + (inputless G O B).card := by
  rw [← N.input_count]
  exact N.supplement_bound

end NormalBlocks

/-- Normalize an arbitrary optimum, including all inputless blocks. -/
theorem IsOptimal.normalized (h : IsOptimal (triangles G) F) (hn : Nonempty V) :
    ∃ O B, NormalBlocks G O B ∧ extended G (B ∪ O) = extended G F ∧
      (B ∪ O).card = F.card ∧ (supplement G (B ∪ O)).card ≤
        (supplement G O).card + (inputless G O B).card := by
  obtain ⟨B,extra,hb,he,hi,hall⟩ := h.feasible.block_representatives hn
  obtain ⟨f,_,_,N,heq,hcard⟩ := h.normalize_blocks hb he hi hall
  exact ⟨_,_,N,heq,hcard,N.supplement_bound⟩

end Tuza
