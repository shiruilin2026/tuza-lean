import Tuza.MediumSides

/-! # One medium, with ordinary strong singles or fans -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

theorem BroadPair.path (A : C.BroadPair a b x) (B : C.BroadPair b c z)
    (ho : IsOptimal (triangles G) F) (L : C.OmittedSet E)
    (ha : {tri a b x} ∈ F) (hb : {tri b c z} ∈ F)
    (hab : s(a,b) ∈ E) (hbc : s(b,c) ∈ E) (hac : a ≠ c) :
    PathFour (C.HasBasicTip a x) (C.HasBasicTip b x)
      (C.HasBasicTip b z) (C.HasBasicTip c z) := by
  refine path_four_pairs (A.lists ho ha).1 (B.lists ho hb).1 ?_
  rcases A with A|A
  · rcases B with B|B
    · exact (A.lists ho ha).adjacent (B.lists ho hb) L hab hbc hac
    · exact adjacentTips_of_two (.inr B.left)
  · exact adjacentTips_of_two (.inl A.right)

namespace ThreeFrame
variable (A : C.MediumFirst a b x) (hi : C.DistinctInputs)

include M h hn A
/-- The fixed short tip at cz leaves the long list at bz between two
prescribed tips. Use a mark through a and the basic option at ax. -/
theorem mark_against_fan (hp : Three (C.HasBasicTip b z))
    (hv : C.HasBasicTip c z v) (hu : C.HasMarkedTip a y u)
    (hm : C.OpenTip a y u r) (hr : r ∈ C.marks) (he : r = s(a,u))
    (hl : Two (C.HasBasicTip c y)) (hw : ∃ w, C.HasBasicTip a y w) : False := by
  obtain ⟨t,ht⟩ := A.short
  have ht' := (ht t).mpr rfl
  have ht2 : C.AtTerminal a c y r := ⟨⟨hr,⟨u,hm⟩,hw,hl⟩,u,he,hm⟩
  have hut := ht2.avoid_adjacent h.feasible he ht'
  obtain ⟨w,hw,hne⟩ := hl.avoid v
  have hwu : w ≠ u := fun hh => hu.not_basic h M.acy (tip_edge _ _ _)
    (by simp [tri]) (hh ▸ hw)
  obtain ⟨l,m,hl',hm',htl,hlm,hmv⟩ := two_vertex_gap A.long hp.first_two (.inr hp) t v
  exact M.no_sparse_cycle h hn (R := {r}) (SparseRequests.one C r)
    ⟨t,l,m,v,w,u,.inl ht',.inl hl',.inl hm',.inl hv,.inl hw,.inr ⟨r,by simp,hm⟩,
      htl,hlm,hmv,hne.symm,hwu,hut⟩

include hi
theorem near_terminal_mark (B : C.BroadPair b c z)
    (hb : ∃ t, C.HasBasicTip a y t) (hl : Two (C.HasBasicTip c y))
    (hm : C.OpenTip a y u r) (hr : r ∈ C.marks) : False := by
  have hd : C.WeakBasic c a y := .inr ⟨hl,hb⟩
  have hwb := OrdinaryPair.weak (C := C) (.inl B) h M.bcz
  rcases hm.side with he|he
  · rcases B with B|B
    · rcases B with ⟨hp,hq,_⟩|@⟨v,_,ht,hq⟩|⟨_,ht,hp⟩
      · exact M.medium_clear h hn A (WeakPair.close hd hp hq)
      · obtain ⟨t,ht'⟩ := hb
        obtain ⟨p,q,hp,hq',hvp,hpq,hqt⟩ := left_three_gap hq hl v t
        exact M.medium_clear h hn A ⟨_,p,q,t,(ht _).mpr rfl,hp,hq',ht',hvp,hpq,hqt⟩
      · exact M.mark_against_fan h hn A hp ((ht _).mpr rfl) ⟨r,hr,hm⟩ hm hr he hl hb
    · exact M.far_two h hn hi A B.two hd
  exact M.near_extra_choice h hn hi A hwb hm hr hb hl (by simp [he])

theorem one_medium (L : C.OmittedSet E)
    (B : C.OrdinaryPair b c z) (D : C.OrdinaryPair c a y) : False := by
  have hs : {tri c a y} ∈ F := by rw [tri_swap]; exact M.acy
  rcases B with B|B
  · rcases D with D|⟨hb,⟨i,hi'⟩,hl⟩|⟨hb,⟨i,hi'⟩,hl⟩
    · exact M.medium_clear h hn A (B.path D h L M.bcz hs M.bc
        (by rw [Sym2.eq_swap]; exact M.ac) (tri_distinct M.abc).1.symm)
    · obtain ⟨_,r,hr,hm⟩ := hi'.tip
      exact M.near_mark_choice h hn hi A (OrdinaryPair.weak (.inl B) h M.bcz) hm hr hb hl
    · obtain ⟨_,r,hr,hm⟩ := hi'.tip
      exact M.near_terminal_mark h hn A hi B hb hl hm hr
  · exact M.far_two h hn hi A (B.two h M.bcz) (D.weak h hs)

end ThreeFrame
end Tuza.ColorPlan
