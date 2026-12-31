import Tuza.Special
import Tuza.GuardEnds

/-! # Avoiding a released input near a special base (Lemma 7.2) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q i : PageGroup (Sym2 V)}
    {x y z u v w l m t q : V} {r s k d : Sym2 V}

/-- The second ordinary base has been released in the full coloring. -/
structure SpecialInput (C : ColorPlan G F) (P Q : PageGroup (Sym2 V))
    (u v w x y z : V) (d : Sym2 V) : Prop extends C.SpecialFrame P u v w x y z where
  released : Q ∈ C.release
  source : s(v,w) ∈ fixedEdges Q
  input : d ∈ closings G Q

namespace SpecialInput
variable (J : C.SpecialInput P Q u v w x y z d)
include J

theorem calls : C.Calls s(v,w) d := ⟨_,J.released,J.source,J.input⟩

theorem source_book : Q ∈ books (F \ C.B) := C.ordinary J.released

theorem books_ne (h : IsFeasible (triangles G) F) : P ≠ Q := by
  rintro rfl
  obtain ⟨hi,hic⟩ := mem_filter.mp J.book
  have hc := (h.valid _ (mem_sdiff.mp hi).1).fixed_card (triangles_triple G)
  rw [ite_eq_left hic] at hc
  have eq := card_le_one.mp (by omega : (fixedEdges P).card ≤ 1) _ J.base _ J.source
  have hn := tri_distinct J.triangle
  rw [Sym2.eq_iff] at eq
  grind only

theorem misses_corner (h : IsFeasible (triangles G) F) (hl : l = x ∨ l = y) : l ∉ d := by
  intro hm
  have hp : s(v,l) ∈ support P := by
    rcases hl with rfl|rfl
    · exact J.toClosingSite.reverse.spoke h
    · exact J.toClosingSite.reverse.swap.spoke h
  have ho := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  have hq := ho.tip_spoke J.source_book J.source J.input hm
  exact J.books_ne h (ho.owner (mem_filter.mp J.book).1 (mem_filter.mp J.source_book).1 hp hq.1)

theorem misses_triangle (h : IsFeasible (triangles G) F) : d ∉ tri u v w := by
  obtain ⟨hi,hic⟩ := mem_filter.mp J.source_book
  have hv : v ∉ d := fun hv =>
    ((h.valid _ (mem_sdiff.mp hi).1).base_to_tip hic J.source J.input (by simp) hv).1 rfl
  intro hm
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact hv (by simp)
  · exact J.exterior J.calls.extended_mem
  · exact hv (by simp)

/-- The spokes through v exclude a loose edge between a corner of
the closing and an endpoint of the released input. -/
theorem cross (h : IsOptimal (triangles G) F)
    (hl : l = x ∨ l = y) (hm : m ∈ d) (he : s(l,m) ∈ G.edgeSet)
    (hk : C.Tag s(l,m) k) : False := by
  have ho := h.feasible.mono (show F \ C.B ⊆ F from sdiff_subset)
  have h₁ : s(v,l) ∈ support P ∧ s(v,l) ∉ core (F \ C.B) :=
    ho.tip_spoke J.book J.toClosingSite.reverse.base J.closing (by simp [hl])
  have h₂ := ho.tip_spoke J.source_book J.source J.input hm
  have hv := ho.support_edge (mem_filter.mp J.book).1 h₁.1
  have hw := ho.support_edge (mem_filter.mp J.source_book).1 h₂.1
  have ht := triangle_mem G (show G.Adj v l from hv) (show G.Adj l m from he)
    (show G.Adj v m from hw).symm
  have hp : C.OrdinarySpoke s(v,l) := ⟨_,J.book,h₁.1,h₁.2⟩
  have hq : C.OrdinarySpoke s(v,m) := ⟨_,J.source_book,h₂.1,h₂.2⟩
  exact C.no_two_books h ht (book_sides _ _ _) (C.tag_out h.feasible hk)
    (C.nonbase_blue hp.nonbase) (C.nonbase_blue hq.nonbase)
    J.book J.source_book (J.books_ne h.feasible) h₁.1 h₂.1

/-- The input's block, if present, misses the base endpoint w and
both endpoints of the special closing. -/
theorem block_away (h : IsOptimal (triangles G) F) (hi : i ∈ C.B)
    (hd : d ∈ C.zone i) : ¬ OnGroup i w ∧ ∀ l, l = x ∨ l = y → ¬ OnGroup i l := by
  obtain ⟨hif,hic⟩ := mem_filter.mp (C.sub hi)
  have hv := h.feasible.valid _ hif
  obtain ⟨m,hm⟩ : ∃ m, m ∈ d := by
    cases d using Sym2.ind with | h a b => exact ⟨a,by simp⟩
  have hmi := zone_on hd hm
  have hcl := (C.closes _ hi).1
  constructor
  · intro hw
    obtain ⟨hq,hqc⟩ := mem_filter.mp J.source_book
    have hs := (h.feasible.valid _ (mem_sdiff.mp hq).1).base_to_tip hqc J.source J.input
      (by simp : w ∈ _) hm
    exact disjoint_left.mp (C.rest_disjoint h.feasible hq hi) hs.2
      (hv.block_pair hic hcl hw hmi hs.1)
  intro l hl hli
  have hn : l ≠ m := fun he => J.misses_corner h.feasible hl (he.symm ▸ hm)
  have hx := hv.block_pair hic hcl hli hmi hn
  exact J.cross h hl hm (hv.block_edge hcl hx) (k := C.extra i) (.inr ⟨i,hi,rfl,hx⟩)

/-- A witness on either demand misses the input once their block
requests have been separated. -/
theorem misses_tip (h : IsOptimal (triangles G) F) (hl : l = x ∨ l = y)
    (X : C.OpenTip l z t r) (hsep : C.Separate r d) : d ∉ tri l z t := by
  intro hm
  have hn := J.misses_corner h.feasible hl
  have heq : d = s(z,t) := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|hh
    · exact False.elim (hn (by simp))
    · exact False.elim (hn (by simp))
    exact hh
  obtain ⟨k,hk⟩ := X.classed
  rcases X.side with hr|hr
  · exact J.cross h hl (by simp [heq] : t ∈ d)
      (triangle_subset_edges G X.triangle (tip_edge _ _ _)) (hr ▸ hk)
  have hrd := hr.trans heq.symm
  rw [hrd] at hk hsep
  rcases hk with ⟨hno,_⟩|⟨i,hi,_,hdi⟩
  · exact hno J.calls.extended_mem
  have hz : d ∈ C.zone i := by rw [zone,ite_eq_left hi]; exact hdi
  exact hsep _ hi hz hz

theorem select (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z) :
    ∃ t q r s, C.Pick u w x y z x t r ∧ C.Pick u w x y z y q s ∧
      t ≠ q ∧ C.Separate r s ∧ C.Separate r d ∧ C.Separate s d := by
  by_cases hw : z = w
  case neg => exact J.toSpecialFrame.pair_avoiding h L (.inl hw)
  have away {l t r} (hl : l = x ∨ l = y) (X : C.OpenTip l z t r) : C.Separate r d := by
    intro i hi hr hd
    obtain ⟨hw',hn⟩ := J.block_away h hi hd
    exact (X.meets_zone hi hr).elim (hn _ hl) (fun hz => hw' (hw ▸ hz))
  obtain ⟨t,q,r,s,ht,hq,hne,hsep,ha,hb⟩ := J.toSpecialFrame.choose_pair h L
  exact ⟨t,q,r,s,⟨.inl rfl,ht,ha⟩,⟨.inr rfl,hq,hb⟩,hne,hsep,
    away (.inl rfl) ht,away (.inr rfl) hq⟩

end SpecialInput
end Tuza.ColorPlan
