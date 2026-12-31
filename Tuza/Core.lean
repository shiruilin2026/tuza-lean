import Tuza.Books
import Tuza.One
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core, distinct closings and the exceptional triangles (§§2, 11)

This treatment uses every book, before blocks are distinguished. No orientation
of an unordered edge or order of the pages is part of the data.
-/
namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}
  {g : PageGroup E} {F : GroupFamily E}

/-- All edges of a single or the unique base of a book. -/
def fixedEdges (g : PageGroup E) : Finset E :=
  (support g).filter fun e => ∀ t ∈ g, e ∈ t

def core (F : GroupFamily E) : Finset E := F.biUnion fixedEdges

@[simp] theorem fixed_single (t : Finset E) : fixedEdges {t} = t := by
  ext e
  simp [fixedEdges]

@[simp] theorem fixed_pair (t u : Finset E) : fixedEdges {t,u} = t ∩ u := by
  ext e
  simp only [fixedEdges, mem_filter, support_pair, mem_union, mem_inter, forall_mem_insert,
    mem_singleton, forall_eq]
  tauto

theorem fixed_subset (g : PageGroup E) : fixedEdges g ⊆ support g := filter_subset _ _

theorem core_subset (F : GroupFamily E) : core F ⊆ occupied F := by
  intro e he
  obtain ⟨g,hg,h⟩ := mem_biUnion.mp he
  exact support_subset_occupied hg (fixed_subset _ h)

theorem ValidGroup.fixed_card (h : ValidGroup H g) (h3 : TripleSystem H) :
    (fixedEdges g).card + (if g.card = 2 then 2 else 0) = 3 := by
  rcases h with ⟨t,ht,rfl⟩ | ⟨t,_,u,_,h,hi,rfl⟩
  · simp [h3 _ ht]
  · simp [hi, card_pair h]

theorem IsFeasible.card_core (h : IsFeasible H F) (h3 : TripleSystem H) :
    (core F).card + 2 * (books F).card = 3 * F.card := by
  have hp : (F : Set (PageGroup E)).PairwiseDisjoint fixedEdges :=
    fun i hi j hj hne => (h.disjoint hi hj hne).mono (fixed_subset i) (fixed_subset j)
  have hc := sum_congr (s₁ := F) rfl fun i hi => (h.valid i hi).fixed_card h3
  rw [sum_add_distrib, ← sum_filter (fun g : PageGroup E => g.card = 2) (fun _ => 2)] at hc
  unfold core
  rw [card_biUnion hp]
  simpa [books, Nat.mul_comm] using hc

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {A : PageGroup (Sym2 V)} {B : GroupFamily (Sym2 V)} {T : Finset (Sym2 V)}

/-- A vertex incident with the support. -/
def OnGroup (A : PageGroup (Sym2 V)) (x : V) : Prop :=
  ∃ e ∈ support A, x ∈ e

/-- Existing graph edges between group vertices that are absent from its
support. This is empty for a single, and has at most one member for a book. -/
noncomputable def closings (G : SimpleGraph V) (A : PageGroup (Sym2 V)) :
    Finset (Sym2 V) := by
  classical
  exact univ.filter fun e => e ∈ G.edgeSet ∧ e ∉ support A ∧ ∀ x ∈ e, OnGroup A x

theorem mem_closings {e : Sym2 V} :
    e ∈ closings G A ↔ e ∈ G.edgeSet ∧ e ∉ support A ∧ ∀ x ∈ e, OnGroup A x := by
  classical
  simp [closings]

theorem ValidGroup.shape (h : ValidGroup (triangles G) A) (ha : A.card = 2) :
    ∃ a b c d : V, A = {tri a b c, tri a b d} ∧ c ≠ d ∧
      tri a b c ∩ tri a b d = {s(a,b)} := by
  rcases h with ⟨t,_,rfl⟩ | ⟨t,ht,u,hu,hne,hi,rfl⟩
  · simp at ha
  obtain ⟨e, he⟩ := card_eq_one.mp hi
  induction e using Sym2.ind with | h a b =>
  obtain ⟨x,y,z,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  obtain ⟨l,m,n,_,_,_,rfl⟩ := (mem_triangles G).mp hu
  have hm := mem_inter.mp (he.symm ▸ mem_singleton_self s(a,b) :
      s(a,b) ∈ tri x y z ∩ tri l m n)
  obtain ⟨c,hc⟩ := page_form hm.1
  obtain ⟨d,hd⟩ := page_form hm.2
  rw [hc, hd] at hne he ⊢
  exact ⟨a,b,c,d,rfl,fun e => hne (by rw [e]),he⟩

omit [Fintype V] in
theorem on_pair {a b c d x : V} :
    OnGroup {tri a b c, tri a b d} x ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
  constructor
  · rintro ⟨e, he, hx⟩
    rw [support_pair, mem_union] at he
    rcases he with h | h <;> have := endpoint_of_tri h hx <;> tauto
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨s(x,b),by simp [tri],by simp⟩
    · exact ⟨s(a,x),by simp [tri],by simp⟩
    · exact ⟨s(b,x),by simp [tri],by simp⟩
    · exact ⟨s(b,x),by simp [tri],by simp⟩

theorem closing_subset (G : SimpleGraph V) (a b c d : V) :
    closings G {tri a b c, tri a b d} ⊆ {s(c,d)} := by
  intro e he
  induction e using Sym2.ind with | h x y =>
  obtain ⟨hadj, hn, hs⟩ := mem_closings.mp he
  have hne := (show G.Adj x y from hadj).ne
  have hx := on_pair.mp (hs x (by simp))
  have hy := on_pair.mp (hs y (by simp))
  rw [support_pair, mem_union, not_or] at hn
  have h₁ : ¬((x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c)) :=
    fun h => hn.1 (edge_of_endpoints h.1 h.2 hne)
  have h₂ : ¬((x = a ∨ x = b ∨ x = d) ∧ (y = a ∨ y = b ∨ y = d)) :=
    fun h => hn.2 (edge_of_endpoints h.1 h.2 hne)
  rw [mem_singleton, Sym2.eq_iff]
  grind only

theorem ValidGroup.closings_card (h : ValidGroup (triangles G) A) (ha : A.card = 2) :
    (closings G A).card ≤ 1 := by
  obtain ⟨a,b,c,d,rfl,_,_⟩ := h.shape ha
  simpa only [card_singleton] using card_le_card (closing_subset G a b c d)

noncomputable def supplement (G : SimpleGraph V) (B : GroupFamily (Sym2 V)) :
    Finset (Sym2 V) := (books B).biUnion (closings G) \ core B

theorem IsFeasible.supplement_card (h : IsFeasible (triangles G) B) :
    (supplement G B).card ≤ (books B).card := by
  unfold supplement
  apply (card_le_card sdiff_subset).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ books B, 1 := sum_le_sum fun A hA =>
      (h.valid A (mem_filter.mp hA).1).closings_card (mem_filter.mp hA).2
    _ = _ := by simp

/-- The distinct-closing count is exact, even if a closing belongs to
the support of a different book. -/
theorem IsFeasible.initial_size (h : IsFeasible (triangles G) B) :
    (core B ∪ supplement G B).card + 2 * (books B).card =
    3 * B.card + (supplement G B).card := by
  have hd : Disjoint (core B) (supplement G B) := disjoint_sdiff_self_right
  rw [card_union_of_disjoint hd]
  have := h.card_core (triangles_triple G)
  omega


theorem tri_distinct {a b c : V} (h : tri a b c ∈ triangles G) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a :=
  ⟨(show G.Adj a b from triangle_subset_edges G h (by simp [tri] : s(a,b) ∈ tri a b c)).ne,
   (show G.Adj b c from triangle_subset_edges G h (by simp [tri] : s(b,c) ∈ tri a b c)).ne,
   (show G.Adj c a from triangle_subset_edges G h (by simp [tri] : s(c,a) ∈ tri a b c)).ne⟩

theorem pair_closing_mem {a b c d : V} (ht : tri a b c ∈ triangles G)
    (hu : tri a b d ∈ triangles G) (he : s(c,d) ∈ G.edgeSet) :
    s(c,d) ∈ closings G {tri a b c, tri a b d} := by
  refine mem_closings.mpr ⟨he, ?_, ?_⟩
  · obtain ⟨_,h₁,h₂⟩ := tri_distinct ht
    obtain ⟨_,h₃,h₄⟩ := tri_distinct hu
    simp only [support_pair, mem_union, tri, mem_insert, mem_singleton, Sym2.eq_iff]
    grind only
  · intro v hv
    rw [on_pair]
    rcases Sym2.mem_iff.mp hv with h|h <;> tauto

/-- A triangle missed by the core and supplement has an avoiding page
in every group. This includes groups it does not touch. -/
theorem IsFeasible.avoiding (h : IsFeasible (triangles G) B)
    (ht : T ∈ triangles G) (hd : Disjoint T (core B ∪ supplement G B))
    (hA : A ∈ B) : ∃ u ∈ A, Disjoint T u := by
  have miss : Disjoint T (fixedEdges A) := hd.mono_right
    fun _ he => mem_union_left _ (mem_biUnion.mpr ⟨A,hA,he⟩)
  by_cases ha : A.card = 2
  · have hv := h.valid A hA
    obtain ⟨a,b,c,d,rfl,hcd,hi⟩ := hv.shape ha
    by_contra! hh
    have hm (u) (hu : u ∈ ({tri a b c, tri a b d} : PageGroup (Sym2 V))) :=
      not_disjoint_iff.mp (fun hd : Disjoint u T => hh u hu hd.symm)
    have he := two_pages_force G hcd ht (hm (tri a b c) (by simp)) (hm (tri a b d) (by simp))
    rw [fixed_pair, hi] at miss
    have hei := he.resolve_left fun h => disjoint_left.mp miss h (mem_singleton_self _)
    have hcl := pair_closing_mem (hv.subset (by simp : tri a b c ∈ _))
      (hv.subset (by simp : tri a b d ∈ _)) (triangle_subset_edges G ht hei)
    apply disjoint_left.mp hd hei
    by_cases hmem : s(c,d) ∈ core B
    · exact mem_union_left _ hmem
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr
        ⟨_,mem_filter.mpr ⟨hA,ha⟩,hcl⟩,hmem⟩)
  · rcases h.valid _ hA with ⟨t,_,rfl⟩ | ⟨t,_,u,_,hne,_,rfl⟩
    · exact ⟨t,by simp,by simpa using miss⟩
    · exact False.elim (ha (card_pair hne))

/-- Counting the books in the exchange forces three *different* books.
In particular, this proves the assertion about exterior edges without
any hypothesis on the red coloring. -/
theorem IsOptimal.missed (h : IsOptimal (triangles G) B)
    (ht : T ∈ triangles G) (hd : Disjoint T (core B ∪ supplement G B)) :
    T ⊆ occupied B ∧ touched B T ⊆ books B ∧ (touched B T).card = 3 ∧
      ∀ g ∈ touched B T, ∃ u ∈ g, Disjoint T u := by
  have hsub : touched B T ⊆ B := filter_subset _ _
  have ha := fun g hg => h.feasible.avoiding ht hd (hsub (x := g) hg)
  have hlo := h.three_books (triangles_triple G) ht hsub (disjoint_untouched B T) ha
  have hhi := h.feasible.card_touched T
  have hm : books (touched B T) ⊆ touched B T := filter_subset _ _
  have hk := card_le_card hm
  have ht3 := triangles_triple G T ht
  have hs : T ∩ occupied B ⊆ T := inter_subset_left
  have hle := card_le_card hs
  have hbook := eq_of_subset_of_card_le hm (by omega)
  have ht' := eq_of_subset_of_card_le hs (by omega)
  refine ⟨inter_eq_left.mp ht', ?_, by omega, ha⟩
  intro g hg
  exact mem_filter.mpr ⟨hsub hg, (mem_filter.mp (hbook.symm ▸ hg :
    g ∈ books (touched B T))).2⟩

end Tuza
