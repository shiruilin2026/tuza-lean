import Tuza.LateDoubleGuard

/-! # The three disjoint savings patterns in the four-option case (§21)

The old common edge is zu and the two common option reds are xv, xw.
All bits are taken relative to x. -/
namespace Tuza.Requests.Four
open Finset Sym2 Tickets ColorPlan
open Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v w : V}


def pattern (x y z u v w : V) (a b d e : Bool) : Event V :=
  fun c => spin x z false c ∧ spin x y a c ∧ spin x u b c ∧ spin x v d c ∧ spin x w e c

abbrev old (x y z u v w : V) := pattern x y z u v w true false false false
abbrev first (x y z u v w : V) := pattern x y z u v w false true true false
abbrev second (x y z u v w : V) := pattern x y z u v w false true false true

theorem rate (hn : [x, z, y, u, v, w].Nodup) (a b d e : Bool) :
    mass (pattern x y z u v w a b d e) = 1/32 := by
  simp at hn
  let B (i : V) := if i = z then false else if i = y then a else
    if i = u then b else if i = v then d else e
  have hs : x ∉ ({z, y, u, v, w} : Finset V) := by simp; grind only
  have hh := all_spins x _ B hs
  have hc : ({z, y, u, v, w} : Finset V).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair]
    all_goals simp; grind only
  rw [hc, show halfPow 5 = 1 / 32 by decide +kernel] at hh
  rw [←hh]
  congr 1
  ext c
  simp [pattern, B]
  grind only

omit [DecidableEq V] [Fintype V] in
theorem old_state {c : V → Bool} (h : old x y z u v w c) :
    act s(x, z) s(x, u) c ∧ act s(y, z) s(y, u) c ∧
    ¬act s(x, z) s(z, v) c ∧ ¬act s(x, z) s(z, w) c ∧
    ¬act s(x, y) s(y, v) c ∧ ¬act s(x, y) s(y, w) c := by
  simp only [old, pattern, spin, act, Simultaneous, Cut.same_mk] at *
  cases hx : c x <;> simp [hx] at h <;> simp [h]

omit [DecidableEq V] [Fintype V] in
theorem first_state {c : V → Bool} (h : first x y z u v w c) :
    ¬act s(x, z) s(x, u) c ∧ ¬act s(y, z) s(y, u) c ∧
    act s(x, z) s(z, v) c ∧ ¬act s(x, z) s(z, w) c ∧
    act s(x, y) s(y, v) c ∧ ¬act s(x, y) s(y, w) c := by
  simp only [first, pattern, spin, act, Simultaneous, Cut.same_mk] at *
  cases hx : c x <;> simp [hx] at h <;> simp [h]

omit [DecidableEq V] [Fintype V] in
theorem second_state {c : V → Bool} (h : second x y z u v w c) :
    ¬act s(x, z) s(x, u) c ∧ ¬act s(y, z) s(y, u) c ∧
    ¬act s(x, z) s(z, v) c ∧ act s(x, z) s(z, w) c ∧
    ¬act s(x, y) s(y, v) c ∧ act s(x, y) s(y, w) c := by
  simp only [second, pattern, spin, act, Simultaneous, Cut.same_mk] at *
  cases hx : c x <;> simp [hx] at h <;> simp [h]

theorem distinct (h : IsFeasible (triangles G) F)
    (D : C.DoubleOption x z y v w) (A : TicketSingle F x u)
    (B : TicketSingle F y u) (U : TicketOuter G F z u) : [x, z, y, u, v, w].Nodup := by
  have hxy := D.yu.single.rev.adj h
  have hxz := D.xu.single.rev.adj h
  have hzy : G.Adj z y := h.occupied_edges (IsFeasible.single_sub D.single
    (by simp [tri] : s(z, y) ∈ _))
  have huv : u ≠ v := fun he => (show TicketSingle F x v from he ▸ A).no_outer D.xu.red.rev
  have huw : u ≠ w := fun he => (show TicketSingle F x w from he ▸ A).no_outer D.xv.red.rev
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, and_true]
  exact ⟨⟨hxz.ne, hxy.ne, (A.adj h).ne, D.xu.red.rev.adj.ne, D.xv.red.rev.adj.ne⟩,
    ⟨hzy.ne, U.adj.ne, (D.xu.base.adj h).ne, (D.xv.base.adj h).ne⟩,
    ⟨(B.adj h).ne, (D.yu.base.adj h).ne, (D.yv.base.adj h).ne⟩, ⟨huv, huw⟩, ⟨D.ne, not_false⟩⟩

end
end Tuza.Requests.Four
