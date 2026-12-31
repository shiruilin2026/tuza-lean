import Tuza.Core

/-!
# Simultaneous block orientations

Completing a book with its closing gives all six edges on its four vertices.
If a triangle has an edge outside this block, two vertices of the block
are absent from the triangle. Using them as the new base avoids the triangle.
-/

namespace Tuza
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {g : PageGroup (Sym2 V)} {T : Finset (Sym2 V)} {e r : Sym2 V}
  {F B : GroupFamily (Sym2 V)}

/-- Every pair of distinct block vertices belongs to the completed book. -/
theorem ValidGroup.completed (h : ValidGroup (triangles G) g) (hg : g.card = 2)
    (he : e ∈ closings G g) :
    ∃ K : Finset V, K.card = 4 ∧
      ∀ x ∈ K, ∀ y ∈ K, x ≠ y → s(x,y) ∈ insert e (support g) := by
  obtain ⟨a, b, c, d, rfl, hcd, _⟩ := h.shape hg
  obtain ⟨hab, hbc, hca⟩ := tri_distinct (h.subset (by simp : tri a b c ∈ _))
  obtain ⟨_, hbd, hda⟩ := tri_distinct (h.subset (by simp : tri a b d ∈ _))
  have heq := mem_singleton.mp (closing_subset G a b c d he)
  refine ⟨{a,b,c,d}, ?_, ?_⟩
  · simp [card_insert_of_notMem, hab, hca.symm, hda.symm, hbc, hbd, hcd]
  · intro x hx y hy hne
    rw [mem_insert, support_pair, mem_union, heq, Sym2.eq_iff]
    simp only [mem_insert, mem_singleton] at hx hy
    have h₁ := @edge_of_endpoints V _ a b c x y
    have h₂ := @edge_of_endpoints V _ a b d x y
    grind only

theorem ValidGroup.block_edge (h : ValidGroup (triangles G) g)
    (he : e ∈ closings G g) (hr : r ∈ insert e (support g)) : r ∈ G.edgeSet := by
  rcases mem_insert.mp hr with rfl | hm
  · exact (mem_closings.mp he).1
  · obtain ⟨t, ht, hrt⟩ := mem_biUnion.mp hm
    exact triangle_subset_edges G (h.subset ht) hrt

private theorem two_base_vertices {K : Finset V} (hk : K.card = 4)
    (ht : T ∈ triangles G) (hr : r ∈ T)
    (hrk : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → s(x,y) ≠ r) :
    ∃ p ∈ K, ∃ q ∈ K, p ≠ q ∧ ∀ i ∈ T, p ∉ i ∧ q ∉ i := by
  obtain ⟨a, b, c, hab, hbc, hca, rfl⟩ := (mem_triangles G).mp ht
  obtain ⟨x,y,z, heq, hx⟩ : ∃ x y z, tri a b c = tri x y z ∧ x ∉ K := by
    by_cases ha : a ∈ K
    · by_cases hb : b ∈ K
      · by_cases hc : c ∈ K
        · simp only [tri, mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact False.elim (hrk a ha b hb hab.ne rfl)
          · exact False.elim (hrk b hb c hc hbc.ne rfl)
          · exact False.elim (hrk c hc a ha hca.ne rfl)
        · exact ⟨c, a, b, (tri_rotate _ _ _).symm, hc⟩
      · exact ⟨b, c, a, tri_rotate _ _ _, hb⟩
    · exact ⟨a, b, c, rfl, ha⟩
  have hcount : 1 < (K \ {y,z}).card := by
    have := card_sdiff_add_card_inter K {y,z}
    have hl : (K ∩ {y,z}).card ≤ 2 := (card_le_card inter_subset_right).trans card_le_two
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hcount
  have havoid (w) (hw : w ∈ K \ {y,z}) (i) (hi : i ∈ tri x y z) : w ∉ i := by
    intro hwi
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hw
    rcases endpoint_of_tri hi hwi with he | he | he
    · exact hx (he ▸ hm)
    · exact hn (by simp [he])
    · exact hn (by simp [he])
  rw [heq]
  exact ⟨p, (mem_sdiff.mp hp).1, q, (mem_sdiff.mp hq).1, hpq, fun i hi =>
    ⟨havoid p hp i hi, havoid q hq i hi⟩⟩

/-- Orient a single block away from any triangle having an edge outside it. -/
theorem ValidGroup.orient_away (h : ValidGroup (triangles G) g) (hg : g.card = 2)
    (he : e ∈ closings G g) (ht : T ∈ triangles G) (hr : r ∈ T)
    (hro : r ∉ insert e (support g)) :
    ∃ i : PageGroup (Sym2 V), ValidGroup (triangles G) i ∧ i.card = 2 ∧
      support i ⊆ insert e (support g) ∧ Disjoint (support i) T := by
  obtain ⟨K, hk, hed⟩ := h.completed hg he
  obtain ⟨p, hp, q, hq, hpq, haway⟩ := two_base_vertices hk ht hr
    (fun x hx y hy hne heq => hro (heq ▸ hed x hx y hy hne))
  have hsub : ({p,q} : Finset V) ⊆ K := insert_subset hp (singleton_subset_iff.mpr hq)
  have hrem : (K \ {p,q}).card = 2 := by rw [card_sdiff_of_subset hsub, hk, card_pair hpq]
  obtain ⟨a, b, hab, habK⟩ := card_eq_two.mp hrem
  have ha : a ∈ K \ {p,q} := by rw [habK]; simp
  have hb : b ∈ K \ {p,q} := by rw [habK]; simp
  have hpage (w) (hw : w ∈ K \ {p,q}) : tri p q w ∈ triangles G ∧
      tri p q w ⊆ insert e (support g) ∧ Disjoint (tri p q w) T := by
    obtain ⟨hwK, hne⟩ := mem_sdiff.mp hw
    have hpq' := hed p hp q hq hpq
    have hqw := hed q hq w hwK (fun heq => hne (by simp [heq]))
    have hwp := hed w hwK p hp (fun heq => hne (by simp [heq]))
    refine ⟨triangle_mem G (h.block_edge he hpq') (h.block_edge he hqw) (h.block_edge he hwp),
      insert_subset hpq' (insert_subset hqw (singleton_subset_iff.mpr hwp)), ?_⟩
    refine disjoint_left.mpr fun i hi hi' => ?_
    simp only [tri, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (haway _ hi').1 (by simp)
    · exact (haway _ hi').2 (by simp)
    · exact (haway _ hi').1 (by simp)
  obtain ⟨hat, has, had⟩ := hpage a ha
  obtain ⟨hbt, hbs, hbd⟩ := hpage b hb
  have hbase : tri p q a ∩ tri p q b = {s(p,q)} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨by simp [tri], ?_⟩
    intro i hi
    obtain ⟨hia, hib⟩ := mem_inter.mp hi
    by_contra hne
    have hnot : a ∉ i := by
      intro hm
      have han := (mem_sdiff.mp ha).2
      rcases endpoint_of_tri hib hm with h1 | h1 | h1
      · exact han (by simp [h1])
      · exact han (by simp [h1])
      · exact hab h1
    simp only [tri, mem_insert, mem_singleton] at hia
    rcases hia with rfl | rfl | rfl
    · contradiction
    · exact hnot (by simp)
    · exact hnot (by simp)
  have hne : tri p q a ≠ tri p q b := by
    intro heq
    rw [heq, inter_self] at hbase
    have := triangles_triple G _ hbt
    simp [hbase] at this
  exact ⟨{tri p q a, tri p q b}, Or.inr ⟨_, hat, _, hbt, hne, card_eq_one.mpr ⟨_,hbase⟩, rfl⟩,
    card_pair hne, by rw [support_pair]; exact union_subset has hbs,
    by rw [support_pair]; exact disjoint_union_left.mpr ⟨had, hbd⟩⟩

/-- The selected completed blocks have pairwise disjoint edges, since their
added edges are distinct and lie outside the original union of supports. -/
theorem IsFeasible.completed_disjoint (h : IsFeasible (triangles G) F) (hB : B ⊆ books F)
    {extra : PageGroup (Sym2 V) → Sym2 V}
    (hout : ∀ g ∈ B, extra g ∉ occupied F) (hinj : Set.InjOn extra ↑B) :
    (B : Set (PageGroup (Sym2 V))).PairwiseDisjoint (fun g => insert (extra g) (support g)) := by
  have hs : B ⊆ F := Subset.trans hB (filter_subset _ _)
  intro i hi j hj hne
  change Disjoint (insert (extra i) (support i)) (insert (extra j) (support j))
  rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
  exact ⟨⟨fun he => hne (hinj hi hj he),
    fun he => hout i hi (support_subset_occupied (hs hj) he)⟩,
    fun he => hout j hj (support_subset_occupied (hs hi) he),
    h.disjoint (hs hi) (hs hj) hne⟩

/-- Simultaneously orient the selected blocks away from an exterior triangle.
The map records the replacement of each book; no two replacements coincide. -/
theorem IsOptimal.orient_blocks (h : IsOptimal (triangles G) F) (hB : B ⊆ books F)
    {extra : PageGroup (Sym2 V) → Sym2 V}
    (hex : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (hinj : Set.InjOn extra ↑B) (ht : T ∈ triangles G) (hr : r ∈ T)
    (hro : r ∉ occupied F ∪ supplement G F) :
    ∃ f : PageGroup (Sym2 V) → PageGroup (Sym2 V), Set.InjOn f ↑B ∧
      (∀ g ∈ B, (f g).card = 2 ∧ support (f g) ⊆ insert (extra g) (support g) ∧
        Disjoint (support (f g)) T) ∧ IsOptimal (triangles G) (B.image f ∪ (F \ B)) := by
  have hs : B ⊆ F := Subset.trans hB (filter_subset _ _)
  have h3 := triangles_triple G
  have hpair := h.feasible.completed_disjoint hB (fun g hg => (hex g hg).2) hinj
  have hlocal (g) (hg : g ∈ B) : ∃ i, ValidGroup (triangles G) i ∧ i.card = 2 ∧
      support i ⊆ insert (extra g) (support g) ∧ Disjoint (support i) T := by
    have hnot : extra g ∉ core F := fun hx => (hex g hg).2 (core_subset F hx)
    have hsup : extra g ∈ supplement G F :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨g, hB hg, (hex g hg).1⟩, hnot⟩
    refine (h.feasible.valid g (hs hg)).orient_away (mem_filter.mp (hB hg)).2
      (hex g hg).1 ht hr fun hm => hro ?_
    rcases mem_insert.mp hm with rfl | hmem
    · exact mem_union_right _ hsup
    · exact mem_union_left _ (support_subset_occupied (hs hg) hmem)
  let f (g : PageGroup (Sym2 V)) := if hg : g ∈ B then (hlocal g hg).choose else g
  have hf (g) (hg : g ∈ B) : ValidGroup (triangles G) (f g) ∧ (f g).card = 2 ∧
      support (f g) ⊆ insert (extra g) (support g) ∧ Disjoint (support (f g)) T := by
    simpa [f, hg] using (hlocal g hg).choose_spec
  have hdis {i j} (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
      Disjoint (support (f i)) (support (f j)) :=
    (hpair hi hj hne).mono (hf _ hi).2.2.1 (hf _ hj).2.2.1
  have hfij : Set.InjOn f ↑B := by
    intro i hi j hj heq
    by_contra hne
    obtain ⟨e, he⟩ := (hf i hi).1.support_nonempty h3
    exact disjoint_left.mp (hdis hi hj hne) he (heq ▸ he)
  have hnew : IsFeasible (triangles G) (B.image f) := by
    constructor
    · intro i hi
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
      exact (hf g hg).1
    · intro i hi j hj hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
      exact hdis ha hb (fun he => hne (congrArg f he))
  have hdrest : Disjoint (occupied (B.image f)) (occupied (F \ B)) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun i hi => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    refine Disjoint.mono_left (hf g hg).2.2.1 (disjoint_insert_left.mpr ⟨?_, ?_⟩)
    · intro hx
      obtain ⟨j, hj, he⟩ := mem_biUnion.mp hx
      exact (hex g hg).2 (support_subset_occupied (mem_sdiff.mp hj).1 he)
    · exact (h.feasible.disjoint_parts hs).mono_left (support_subset_occupied hg)
  have hb : books B = B := filter_eq_self.mpr fun _ hg => (mem_filter.mp (hB hg)).2
  have hb' : books (B.image f) = B.image f := by
    refine filter_eq_self.mpr fun i hi => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    exact (hf g hg).2.1
  have hc := card_image_of_injOn hfij
  have hscore : score (B.image f) = score B := by
    rw [score, score, hb', hb, hc]
  exact ⟨f, hfij, fun g hg => (hf g hg).2, h.exchange_optimal h3 hs hnew hdrest hscore hc⟩

/-- After reorientation, exactly the groups in the unchanged part that
originally touched the triangle still touch it, on exactly the same edges. -/
theorem IsOptimal.rotate_blocks (h : IsOptimal (triangles G) F) (hB : B ⊆ books F)
    {extra : PageGroup (Sym2 V) → Sym2 V}
    (hex : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (hinj : Set.InjOn extra ↑B) (ht : T ∈ triangles G) (hr : r ∈ T)
    (hro : r ∉ occupied F ∪ supplement G F) :
    ∃ F', IsOptimal (triangles G) F' ∧ F \ B ⊆ F' ∧
      occupied F' ∩ T = occupied (F \ B) ∩ T ∧
      touched F' T = touched (F \ B) T ∧
      ∀ i ∈ F', ¬Disjoint T (support i) → i ∈ F \ B := by
  obtain ⟨f, _, hf, hopt⟩ := h.orient_blocks hB hex hinj ht hr hro
  have hd (i) (hi : i ∈ B.image f) : Disjoint (support i) T := by
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hi
    exact (hf g hg).2.2
  have ho : Disjoint (occupied (B.image f)) T :=
    (disjoint_biUnion_left _ _ _).mpr hd
  have hm (i) (hi : i ∈ B.image f ∪ (F \ B)) (hnd : ¬Disjoint T (support i)) : i ∈ F \ B :=
    (mem_union.mp hi).resolve_left (fun hmem => hnd (hd i hmem).symm)
  refine ⟨_, hopt, subset_union_right, ?_, ?_, hm⟩
  · unfold occupied at ho ⊢
    rw [union_biUnion, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp ho, empty_union]
  · ext i
    simp only [touched, mem_filter]
    exact ⟨fun h => ⟨hm i h.1 h.2, h.2⟩, fun h => ⟨mem_union_right _ h.1, h.2⟩⟩

end Tuza
