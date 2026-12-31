import Tuza.ChordScore

/-! # The three-omission exchange using basic lists, with arbitrary chords -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

def BasicCycle (C : ColorPlan G F) (a b c x y z : V) : Prop :=
  CycleSix (C.HasBasicTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z) (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y)

/-- A demand can avoid a prescribed extra. A fixed tip of a fan also
works here whenever its exterior edge goes through the terminal. -/
def AvoidsExtra (C : ColorPlan G F) (l m : V) : Prop :=
  ∀ t, ∃ u, C.HasBasicTip l m u ∧ (u ≠ t ∨ ¬ OuterEdge G F m u)

theorem Two.avoidsExtra (hw : Two (C.HasBasicTip a x)) : C.AvoidsExtra a x := by
  intro t
  obtain ⟨u,hu,hn⟩ := hw.avoid t
  exact ⟨u,hu,.inl hn⟩

namespace ThreeFrame
include M h

theorem no_outer_cycle (hxy : ¬ OuterEdge G F x y) (hxz : ¬ OuterEdge G F x z)
    (hyz : ¬ OuterEdge G F y z) (hcy : C.BasicCycle a b c x y z) : False := by
  have hn {u v : V} (he : s(u,v) ∈ tri x y z) : ¬ OuterEdge G F u v := by
    unfold OuterEdge
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
    rcases he with he|he|he
    · rw [he]; exact hxy
    · rw [he]; exact hxz
    · rw [he]; exact hyz
  obtain ⟨_,_,_,_,_,_,w0,w1,w2,w3,w4,w5,h01,h12,h23,h34,h45,h50⟩ := hcy
  obtain ⟨h0,ht0⟩ := M.basic_out h (by simp) (by simp [book_sides]) w0 hn
  obtain ⟨h1,ht1⟩ := M.basic_out h (by simp) (by simp [book_sides]) w1 hn
  obtain ⟨h2,ht2⟩ := M.basic_out h (by simp) (by simp [book_sides]) w2 hn
  obtain ⟨h3,ht3⟩ := M.basic_out h (by simp) (by simp [book_sides]) w3 hn
  obtain ⟨h4,ht4⟩ := M.basic_out h (by simp) (by simp [book_sides]) w4 hn
  obtain ⟨h5,ht5⟩ := M.basic_out h (by simp) (by simp [book_sides]) w5 hn
  obtain ⟨Q,hp⟩ := Prepared.cycle M.nodup h0 ht0 h1 ht1 h2 ht2 h3 ht3 h4 ht4 h5 ht5
    h01 h50.symm h12 h23 h34 h45
  exact M.impossible h sdiff_subset hp

theorem right_end (hyz : ¬ OuterEdge G F y z) (w : C.AvoidsExtra c y) :
    ∃ u, AtDemand G F (tripleD a b c x y z) c y u ∧ u ∉ sixPoints a b c x y z := by
  obtain ⟨u,hw,hu⟩ := w x
  refine ⟨u,M.basic_out h (by simp) (by simp [book_sides]) hw ?_⟩
  intro he ho
  have hd := M.nodup
  simp at hd
  have hne := hu.resolve_right (not_not.mpr ho)
  have hne' : u ≠ z := fun heq => hyz (heq ▸ ho)
  simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at he
  grind only

theorem two_outer (q : OuterEdge G F x y) (r : OuterEdge G F x z)
    (w : C.AvoidsExtra c y) : False := by
  obtain ⟨u,h0,ht0⟩ := M.right_end h (q.no_third h r) w
  obtain ⟨Q,hp⟩ := Prepared.chordPair M.nodup h0 ht0
  exact M.pair_score h q r hp

theorem one_outer (q : OuterEdge G F x y) (hxz : ¬ OuterEdge G F x z)
    (hyz : ¬ OuterEdge G F y z) (w : C.AvoidsExtra b x)
    (w' : C.AvoidsExtra c y) (l : Two (C.HasBasicTip b z)) : False := by
  obtain ⟨u,hw,hu⟩ := w y
  have hd := M.nodup
  simp at hd
  have hx : s(x,u) ∈ tri x y z → ¬ OuterEdge G F x u := by
    intro he ho
    have hne := hu.resolve_right (not_not.mpr ho)
    have hne' : u ≠ z := fun heq => hxz (heq ▸ ho)
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at he
    grind only
  obtain ⟨h0,ht0⟩ := M.basic_out h (by simp) (by simp [book_sides]) hw hx
  obtain ⟨v,hv,hn⟩ := l.avoid u
  have hz : s(z,v) ∈ tri x y z → ¬ OuterEdge G F z v := by
    intro he ho
    have hne : v ≠ x := fun heq => hxz (heq ▸ ho.flip)
    have hne' : v ≠ y := fun heq => hyz (heq ▸ ho.flip)
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at he
    grind only
  obtain ⟨h1,ht1⟩ := M.basic_out h (by simp) (by simp [book_sides]) hv hz
  obtain ⟨_,h2,ht2⟩ := M.right_end h hyz w'
  obtain ⟨Q,hp⟩ := Prepared.chordPath M.nodup h0 ht0 h1 ht1 h2 ht2 hn.symm
  exact M.path_score h q hp

end ThreeFrame
end Tuza.ColorPlan
