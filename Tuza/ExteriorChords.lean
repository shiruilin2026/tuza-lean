import Tuza.CycleExchange
import Tuza.TerminalChord

/-! # Exterior chords and basic witnesses

Only exterior chords can obstruct a basic list. Marked chords require
no assumptions for this part of the proof.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

def OuterEdge (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) (x y : V) : Prop :=
  s(x,y) ∈ G.edgeSet ∧ s(x,y) ∉ extended G F

theorem OuterEdge.flip (q : OuterEdge G F x y) : OuterEdge G F y x := by
  unfold OuterEdge
  rw [Sym2.eq_swap]
  exact q

theorem OuterEdge.free (q : OuterEdge G F x y) : s(x,y) ∉ occupied F :=
  fun he => q.2 (mem_union_left _ he)

include h in
theorem OuterEdge.no_third (q : OuterEdge G F x y) (r : OuterEdge G F x z) :
    ¬ OuterEdge G F y z := by
  intro p
  have ht : tri x y z ∈ triangles G := triangle_mem G q.1 p.1 r.flip.1
  obtain ⟨e,he,heo⟩ := h.occupied_cover (triangles_triple G) _ ht
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact q.free heo
  · exact r.free heo
  · exact p.free heo

namespace ThreeFrame
include M

theorem swapAB : C.ThreeFrame E b a c x z y := by
  refine ⟨by rw [tri_swap]; exact M.abc,by rw [tri_swap]; exact M.abx,
    M.bcz,M.acy,by rw [Sym2.eq_swap]; exact M.ab,M.bc,M.ac,?_,M.cx,M.az,M.byEdge⟩
  have hn := M.nodup
  simp at hn ⊢
  grind only

theorem swapBC : C.ThreeFrame E a c b y x z := by
  refine ⟨by rw [tri_swap_last]; exact M.abc,M.acy,M.abx,by rw [tri_swap]; exact M.bcz,
    M.ac,M.ab,by rw [Sym2.eq_swap]; exact M.bc,?_,M.byEdge,M.cx,M.az⟩
  have hn := M.nodup
  simp at hn ⊢
  grind only

include h

theorem inside_basic {l m u : V} (hl : l ∈ [a,b,c])
    (he : s(l,m) ∈ tri a b x ∪ tri a c y ∪ tri b c z) (w : C.HasBasicTip l m u)
    (hu : u ∈ sixPoints a b c x y z) :
    OuterEdge G F m u ∧ s(m,u) ∈ tri x y z := by
  obtain ⟨k,hk⟩ := w
  obtain ⟨f,_,heq⟩ := hk.openTip.edge
  obtain ⟨hf,hk'⟩ := hk.openTip.ends heq
  have hT := hk.1
  rw [heq] at hT
  have hc := M.internal_chord h.feasible he hT (.inl ⟨hk.2.1,rfl⟩) hf hk'
    (by simpa [sixPoints] using hu)
  have hke : k ∈ tri l m u := by rw [heq]; simp
  have hnl : l ∉ k := by
    intro hv
    have hx := endpoint_of_tri hc hv
    have hd := M.nodup
    simp at hd hl
    grind only
  have hm : k = s(m,u) := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at hke
    rcases hke with rfl|rfl|hke
    · simp at hnl
    · simp at hnl
    · exact hke
  subst k
  exact ⟨⟨triangle_subset_edges G hk.1 (by simp [tri]),hk.2.1⟩,hc⟩

theorem basic_out {l m u : V} (hl : l ∈ [a,b,c])
    (he : s(l,m) ∈ tri a b x ∪ tri a c y ∪ tri b c z) (w : C.HasBasicTip l m u)
    (hh : s(m,u) ∈ tri x y z → ¬ OuterEdge G F m u) :
    AtDemand G F (tripleD a b c x y z) l m u ∧ u ∉ sixPoints a b c x y z := by
  have hout : u ∉ sixPoints a b c x y z := by
    intro hu
    obtain ⟨hp,hp'⟩ := M.inside_basic h hl he w hu
    exact hh hp' hp
  exact ⟨w.ready h.feasible (M.deleted.trans sdiff_subset) inside hout
    (by rw [occupied_eq]; exact he),hout⟩
end ThreeFrame
end Tuza.ColorPlan
