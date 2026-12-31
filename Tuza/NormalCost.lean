import Tuza.Normalize

/-! # Exterior closings and the initial bill after normalization -/

namespace Tuza.NormalBlocks
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B)

include N

theorem blocks_sub : B ⊆ books (B ∪ O) := by
  intro g hg
  have hb : g ∈ books B := by rwa [N.book]
  exact mem_filter.mpr ⟨mem_union_left _ hg,(mem_filter.mp hb).2⟩

theorem exterior {g : PageGroup (Sym2 V)} {e : Sym2 V} (hg : g ∈ B)
    (he : e ∈ closings G g) : e ∉ occupied (B ∪ O) := by
  intro ho
  have hblock : e ∈ blockSet G g := mem_union_left _ he
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp ho
  rcases mem_union.mp hi with hi | hi
  · by_cases heq : g = i
    · exact (mem_closings.mp he).2.1 (heq ▸ hei)
    exact disjoint_left.mp (N.distinct hg hi heq) hblock (mem_union_right _ hei)
  · exact disjoint_left.mp N.separate (mem_biUnion.mpr ⟨g,hg,hblock⟩)
      (support_subset_occupied hi hei)

theorem extra (hn : Nonempty V) :
    ∃ extra : PageGroup (Sym2 V) → Sym2 V,
      ∀ g ∈ B, extra g ∈ closings G g ∧ extra g ∉ occupied (B ∪ O) := by
  obtain ⟨v⟩ := hn
  let extra (g : PageGroup (Sym2 V)) :=
    if hg : g ∈ B then (N.closing g hg).choose else s(v,v)
  refine ⟨extra, fun g hg => ?_⟩
  have he : extra g ∈ closings G g := by
    rw [show extra g = (N.closing g hg).choose by simp [extra,hg]]
    exact (N.closing g hg).choose_spec
  exact ⟨he,N.exterior hg he⟩

theorem ordinary_eq : (B ∪ O) \ B = O := by
  ext i
  simp only [mem_sdiff,mem_union]
  have hh : i ∈ B → i ∉ O := fun hi => disjoint_left.mp N.apart hi
  tauto

theorem initial :
    (extended G (B ∪ O)).card + (bases ((B ∪ O) \ B)).card ≤
      3 * (B ∪ O).card + 3 * (books (B ∪ O)).card := by
  have ho := N.optimal.feasible.mono (show O ⊆ B ∪ O from subset_union_right)
  have hc (g) (hg : g ∈ B) : (blockSet G g).card = 6 := by
    obtain ⟨a,ha⟩ := N.closing _ hg
    have hv := N.optimal.feasible.valid g (mem_union_left O hg)
    have hb := (mem_filter.mp (N.blocks_sub hg)).2
    rw [hv.blockSet_eq hb ha,hv.block_size hb ha]
  have hb : books (B ∪ O) = B ∪ books O := by
    rw [books,filter_union,← show books B = B.filter (fun g => g.card = 2) from rfl,N.book]
    rfl
  have hd : Disjoint B (books O) := N.apart.mono_right (filter_subset _ _)
  rw [N.ordinary_eq,N.all_edges,card_union_of_disjoint N.separate,card_biUnion N.distinct,
    sum_const_nat hc,ho.card_occupied (triangles_triple G),ho.card_bases (triangles_triple G),
    card_union_of_disjoint N.apart,hb,card_union_of_disjoint hd]
  omega

end Tuza.NormalBlocks
