import Tuza.Core

/-!
# Selecting blocks from distinct exterior closings (§2)

Choose one representative book per closing outside the original support.
No book can represent two different edges. The representatives have
disjoint extended supports and replacing their compulsory bases with
their closing edges leaves the initial cost count unchanged.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E]

/-- The bases of the books, excluding every edge of a single. -/
def bases (F : GroupFamily E) : Finset E := core (books F)

theorem bases_subset (F : GroupFamily E) : bases F ⊆ occupied F := by
  intro e he
  obtain ⟨g,hg,heg⟩ := mem_biUnion.mp (core_subset (books F) he)
  exact support_subset_occupied (mem_filter.mp hg).1 heg

private theorem books_sdiff (F B : GroupFamily E) : books (F \ B) = books F \ B := by
  ext g
  simp only [books, mem_filter, mem_sdiff]
  tauto

theorem IsFeasible.card_bases {H : Finset (Finset E)} {F : GroupFamily E}
    (h : IsFeasible H F) (h3 : TripleSystem H) : (bases F).card = (books F).card := by
  have hb : books (books F) = books F := filter_eq_self.mpr fun _ hg => (mem_filter.mp hg).2
  have hc := (h.mono (show books F ⊆ F from filter_subset _ _)).card_core h3
  rw [hb] at hc
  unfold bases
  omega

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)}

/-- The extended support O⁺, including all closing edges. -/
noncomputable def extended (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) : Finset (Sym2 V) :=
  occupied F ∪ supplement G F

theorem card_extended (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) :
    (extended G F).card = (occupied F).card + (supplement G F \ occupied F).card := by
  have he : extended G F = occupied F ∪ (supplement G F \ occupied F) := by
    ext e
    simp only [extended, mem_union, mem_sdiff]
    tauto
  rw [he, card_union_of_disjoint disjoint_sdiff_self_right]

/-- Choosing one book for each exterior closing gives a bijection,
including in the case of no exterior closings. -/
theorem IsFeasible.block_representatives (h : IsFeasible (triangles G) F) (hn : Nonempty V) :
    ∃ (B : GroupFamily (Sym2 V)) (extra : PageGroup (Sym2 V) → Sym2 V),
      B ⊆ books F ∧ (∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F) ∧
      Set.InjOn extra ↑B ∧ B.image extra = supplement G F \ occupied F := by
  classical
  obtain ⟨v⟩ := hn
  let T := supplement G F \ occupied F
  have ht (e : T) : ∃ g ∈ books F, e.val ∈ closings G g :=
    mem_biUnion.mp (mem_sdiff.mp (mem_sdiff.mp e.property).1).1
  let pick (e : T) := (ht e).choose
  let B := T.attach.image pick
  let extra (g : PageGroup (Sym2 V)) : Sym2 V :=
    if hg : (closings G g).Nonempty then hg.choose else s(v,v)
  have hp (e : T) : pick e ∈ books F ∧ e.val ∈ closings G (pick e) := (ht e).choose_spec
  have hinv (e : T) : extra (pick e) = e.val := by
    have hc : (closings G (pick e)).Nonempty := ⟨e.val, (hp e).2⟩
    have hg := mem_filter.mp (hp e).1
    have hle := (h.valid _ hg.1).closings_card hg.2
    dsimp only [extra]
    rw [dite_eq_left hc]
    exact card_le_one.mp hle _ hc.choose_spec _ (hp e).2
  refine ⟨B, extra, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨e,_,rfl⟩ := mem_image.mp hg
    exact (hp e).1
  · intro g hg
    obtain ⟨e,_,rfl⟩ := mem_image.mp hg
    rw [hinv]
    exact ⟨(hp e).2, (mem_sdiff.mp e.property).2⟩
  · intro g hg g' hg' he
    obtain ⟨e,_,rfl⟩ := mem_image.mp hg
    obtain ⟨e',_,rfl⟩ := mem_image.mp hg'
    rw [hinv, hinv] at he
    exact congrArg pick (Subtype.ext he)
  · ext e
    constructor
    · intro he
      obtain ⟨g,hg,rfl⟩ := mem_image.mp he
      obtain ⟨e,_,rfl⟩ := mem_image.mp hg
      rw [hinv]
      exact e.property
    · intro he
      let x : T := ⟨e,he⟩
      exact mem_image.mpr ⟨pick x, mem_image_of_mem pick (mem_attach T x), hinv x⟩

/-- Each new exterior closing offsets exactly one removed compulsory base. -/
theorem IsFeasible.select_blocks (h : IsFeasible (triangles G) F) (hn : Nonempty V) :
    ∃ (B : GroupFamily (Sym2 V)) (extra : PageGroup (Sym2 V) → Sym2 V),
      B ⊆ books F ∧ (∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F) ∧
      Set.InjOn extra ↑B ∧
      (extended G F).card + (bases (F \ B)).card ≤ 3 * F.card + 3 * (books F).card := by
  obtain ⟨B, extra, hb, he, hi, hT⟩ := h.block_representatives hn
  refine ⟨B, extra, hb, he, hi, ?_⟩
  rw [card_extended, ← hT, card_image_of_injOn hi, h.card_occupied (triangles_triple G),
    (h.mono (show F \ B ⊆ F from sdiff_subset)).card_bases (triangles_triple G), books_sdiff]
  have := card_sdiff_add_card_eq_card hb
  omega

/-- The four triangles of a block, including the two faces through its
closing edge. -/
theorem ValidGroup.block_faces {g : PageGroup (Sym2 V)} {e : Sym2 V}
    (h : ValidGroup (triangles G) g) (hg : g.card = 2) (he : e ∈ closings G g) :
    ∃ a b c d : V, g = {tri a b c, tri a b d} ∧ e = s(c,d) ∧
      tri c d a ∈ triangles G ∧ tri c d b ∈ triangles G := by
  obtain ⟨a,b,c,d,rfl,_,_⟩ := h.shape hg
  obtain rfl := mem_singleton.mp (closing_subset G a b c d he)
  have hc := h.subset (by simp : tri a b c ∈ _)
  have hd := h.subset (by simp : tri a b d ∈ _)
  have hcd : G.Adj c d := (mem_closings.mp he).1
  have hca : G.Adj c a := triangle_subset_edges G hc (by simp [tri] : s(c,a) ∈ _)
  have hda : G.Adj d a := triangle_subset_edges G hd (by simp [tri] : s(d,a) ∈ _)
  have hbc : G.Adj b c := triangle_subset_edges G hc (by simp [tri] : s(b,c) ∈ _)
  have hbd : G.Adj b d := triangle_subset_edges G hd (by simp [tri] : s(b,d) ∈ _)
  exact ⟨a,b,c,d,rfl,rfl,triangle_mem G hcd hda hca.symm,triangle_mem G hcd hbd.symm hbc⟩

theorem ValidGroup.block_size {g : PageGroup (Sym2 V)} {e : Sym2 V}
    (h : ValidGroup (triangles G) g) (hg : g.card = 2) (he : e ∈ closings G g) :
    (insert e (support g)).card = 6 := by
  rw [card_insert_of_notMem (mem_closings.mp he).2.1, h.card_support (triangles_triple G),
    ite_eq_left hg]

/-- Adding the distinct external closings to the selected books
preserves pairwise edge-disjointness. -/
theorem IsFeasible.blocks_disjoint (h : IsFeasible (triangles G) F)
    {B : GroupFamily (Sym2 V)} {extra : PageGroup (Sym2 V) → Sym2 V}
    (hb : B ⊆ books F)
    (he : ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied F)
    (hi : Set.InjOn extra ↑B) :
    (B : Set (PageGroup (Sym2 V))).PairwiseDisjoint fun g => insert (extra g) (support g) := by
  intro i hI j hJ hn
  have hIF := (mem_filter.mp (hb hI)).1
  have hJF := (mem_filter.mp (hb hJ)).1
  refine disjoint_left.mpr fun e hei hej => ?_
  rcases mem_insert.mp hei with hei | hei <;> rcases mem_insert.mp hej with hej | hej
  · exact hn (hi hI hJ (hei.symm.trans hej))
  · exact (he i hI).2 (support_subset_occupied hJF (hei ▸ hej))
  · exact (he j hJ).2 (support_subset_occupied hIF (hej ▸ hei))
  exact disjoint_left.mp (h.disjoint hIF hJF hn) hei hej

end Tuza
