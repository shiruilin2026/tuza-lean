import Tuza.TicketPairPay

/-! # The two fresh bits at a class G ticket

The single is axy. The additional short contact uses base av and
red xv. The long contacts have tips v and w. Neither y nor w can
be the third vertex of another use on av.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a x y v w : V} {t : Bool} {D : Tickets.Tests V}

theorem TicketOuter.no_red_pair (A : TicketOuter G F v x) (h : IsOptimal (triangles G) F)
    (H : TicketOuter G F v w) (he : G.Adj x w) (hr : C.Red s(x,w)) : False := by
  have ht := triangle_mem G A.adj he H.adj.symm
  have hn : C.Nonface (tri v x w) := fun i hi hs =>
    A.out (C.block_subset_extended hi (hs (by simp [tri])))
  have hx (e) (he : e ∈ tri v x w) : e ∉ occupied (F \ C.B) := by
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact C.red_out h.feasible (.inl A.out)
    · exact C.red_out h.feasible (.inl H.out)
    exact C.red_out h.feasible hr
  have hd : Disjoint (tri v x w) C.compulsory := by
    refine disjoint_left.mpr fun e he hp => ?_
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hp
    exact hx e he (support_subset_occupied (mem_filter.mp (mem_sdiff.mp hi).1).1 (fixed_subset _ hf))
  obtain ⟨e,he⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (C.two_blue h ht hn hd))
  exact hx e (mem_inter.mp he).1 (mem_sdiff.mp (mem_inter.mp he).2).1

theorem TicketSingle.no_two_red (A : TicketSingle F a y) (h : IsOptimal (triangles G) F)
    (B : TicketOuter G F a w) (had : G.Adj y w) (hr : C.Red s(y,w)) : False := by
  have ht := triangle_mem G (A.adj h.feasible) had B.adj.symm
  rw [book_sides] at ht
  obtain ⟨_,hs,he⟩ := A
  obtain ⟨_,hh⟩ := C.tag_of_red hr
  exact C.no_two_loose h (C.single_nonbase h.feasible hs he) ht
    (k := s(a,w)) (.inl ⟨B.out,rfl⟩) hh

inductive ExtraLong (C : ColorPlan G F) (x y w : V) : Bool → Prop
  | first (b : C.TicketBase x w) (edge : G.Adj y w) (red : C.Red s(y,w)) :
      ExtraLong C x y w false
  | second (b : C.TicketBase y w) (edge : G.Adj x w) (red : C.Red s(x,w)) :
      ExtraLong C x y w true

structure MixedRow (C : ColorPlan G F) (a v x y w : V) (t : Bool) : Prop
    extends C.TicketUse a v x where
  singleGroup : {tri a x y} ∈ F
  long : s(v,y) ∈ C.blue
  distinctTips : w ≠ v
  extra : C.ExtraLong x y w t

namespace MixedRow
variable (H : C.MixedRow a v x y w t)
include H

theorem ay : TicketSingle F a y := ⟨_,H.singleGroup,tip_edge _ _ _⟩

theorem xy : TicketSingle F x y := ⟨_,H.singleGroup,by simp [tri]⟩

theorem clear_y (U : C.TicketUse a v y ∨ C.TicketUse v a y) : False := by
  rcases U with U|U
  · exact U.red.out (mem_union_left _ (in_old_support (mem_sdiff.mp H.long).1))
  exact H.ay.no_outer U.red

theorem clear_w (h : IsOptimal (triangles G) F)
    (U : C.TicketUse a v w ∨ C.TicketUse v a w) : False := by
  rcases U with U|U
  · cases H.extra with
    | first hb _ _ => exact hb.no_outer_pair h H.red.rev U.red.rev
    | second _ he hr => exact H.red.no_red_pair h U.red he hr
  cases H.extra with
  | first _ he hr => exact H.ay.no_two_red h U.red he hr
  | second _ he hr => exact U.single.no_two_red h H.red he.symm (by rw [eq_swap]; exact hr)

theorem apart (h : IsFeasible (triangles G) F) :
    y ≠ a ∧ y ≠ v ∧ y ≠ x ∧ w ≠ a ∧ w ≠ v ∧ w ≠ x ∧ w ≠ y := by
  have hyv : G.Adj v y := h.occupied_edges (in_old_support (mem_sdiff.mp H.long).1)
  refine ⟨(H.ay.adj h).ne.symm,hyv.ne.symm,(H.xy.adj h).ne.symm,?_,H.distinctTips,?_⟩
  · intro hw
    subst w
    cases H.extra with
    | first hb _ _ => exact hb.no_single h H.single.rev
    | second hb _ _ => exact hb.no_single h H.ay.rev
  cases H.extra with
  | first hb he _ => exact ⟨(hb.adj h).ne.symm,he.ne.symm⟩
  | second hb he _ => exact ⟨he.ne.symm,(hb.adj h).ne.symm⟩

theorem discount (hf : IsFeasible (triangles G) F) (c : V → Bool) (hc : c a ≠ c v) (hx : c x = c v) (hy : c y ≠ c v)
    (hw : (c w == c a) = t) :
    Simultaneous c s(x,y) s(y,v) ∧
    ∃ g, tri x y w ∈ C.baseTriangles s(x,y) ∧ g ∈ tri x y w ∧
      (∃ d, C.Calls g d) ∧ ¬ Simultaneous c s(x,y) g := by
  constructor
  · simp [Simultaneous,hx,hy,Ne.symm hy]
  cases H.extra with
  | first hb he hr =>
    have had := hb.adj hf
    obtain ⟨d,hd⟩ := hb
    refine ⟨_,C.mem_baseTriangles.mpr ⟨?_,_,_,_,hd,hr,book_sides _ _ _⟩,tip_edge _ _ _,
      ⟨d,hd⟩,?_⟩
    · exact triangle_mem G (H.xy.adj hf) he had.symm
    simp only [Simultaneous,Cut.same_mk,hx]
    cases ha : c a <;> cases hv : c v <;> cases hu : c w <;> simp [ha,hv,hu] at hc hw ⊢
  | second hb he hr =>
    have had := hb.adj hf
    obtain ⟨d,hd⟩ := hb
    refine ⟨_,C.mem_baseTriangles.mpr ⟨?_,_,_,_,hd,hr,by rw [book_sides,pair_comm]⟩,
      by simp [tri],⟨d,hd⟩,?_⟩
    · exact triangle_mem G (H.xy.adj hf) had he.symm
    simp only [Simultaneous,Cut.same_mk]
    cases ha : c a <;> cases hv : c v <;> cases hu : c w <;> cases hg : c y <;>
      simp [ha,hv,hu,hg] at hc hy hw ⊢

end MixedRow
end Tuza.ColorPlan
