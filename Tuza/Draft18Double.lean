import Tuza.Draft18Joint
import Tuza.ThirdBonus

/-! # Section 17 to Section 18. Geometry of the extra test
at a reciprocal pair with two conditional uses of one single.

The local labels of a nomination are used in either orientation of
the book. For a row with base b x, single b a and red x a, the
additional test is at u and the shared-red addition has demand u b.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {u v : V}

namespace Nomination
variable {N M : C.Nomination} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def doubled18 (N : C.Nomination) (u : V) : Prop :=
  ∃ d l, C.ThirdSpoke u N.a N.b N.y d ∧
    C.SideBase (tri u N.a N.b) s(u,N.a) s(N.a,N.b) s(N.b,N.x) l s(N.a,N.x)

include h
theorem doubled18.unique (h₁ : N.doubled18 u) (h₂ : N.doubled18 v) : u = v := by
  obtain ⟨_,_,A,_⟩ := h₁
  obtain ⟨_,_,B,_⟩ := h₂
  have he := singleton_injective (h.feasible.owner A.lengths.single B.lengths.single
    (by simpa using A.lengths.second : s(N.a,N.b) ∈ _) (by simpa using B.lengths.second))
  have ht := (h.feasible.valid _ A.lengths.single).subset (mem_singleton_self _)
  rw [tri_rotate] at ht
  rw [tri_rotate,tri_rotate v] at he
  exact tri_tip_inj ht he

theorem doubled18.away (h₁ : N.doubled18 u) :
    u ≠ N.b ∧ u ≠ N.x ∧ u ≠ N.a ∧ u ≠ N.y := by
  obtain ⟨_,_,H,K⟩ := h₁
  have hn := tri_distinct ((h.feasible.valid _ H.lengths.single).subset (mem_singleton_self _))
  refine ⟨hn.2.2.symm,?_,hn.1,
    ((show C.TicketBase u N.y from ⟨_,H.third.call⟩).adj h.feasible).ne⟩
  intro he
  exact (show C.TicketBase N.b N.x from ⟨_,K.call⟩).no_single h.feasible
    ⟨_,H.lengths.single,by rw [← he,eq_swap]; exact H.third.edge⟩

theorem doubled18.fresh (h₁ : N.doubled18 u) (he : N.base = M.base) :
    M.a ≠ u := by
  intro ha
  obtain ⟨_,_,H,K⟩ := h₁
  apply H.light_fresh h K
  rw [← ha]
  rcases Sym2.eq_iff.mp he with ⟨hb,hx⟩|⟨hb,hx⟩
  · rw [hb,hx]
    exact .inl M.use
  rw [hb,hx]
  exact .inr M.use

include hi in
theorem doubled18.only (h₁ : N.doubled18 u) (h₂ : M.doubled18 v)
    (he : N.base = M.base) (ha : M.a = N.y) (hN : N.role = .both)
    (hM : M.role = .both) : False := by
  have P := N.probe (.inl hN)
  have Q := M.probe (.inl hM)
  rw [ha] at Q
  rcases Sym2.eq_iff.mp he with ⟨hb,hx⟩|⟨hb,hx⟩
  · rw [← hb,← hx] at Q
    exact P.not_same h Q.toTicketUse
  rw [← hb,← hx] at Q
  have hy := (P.reciprocal h Q).1
  obtain ⟨_,_,H,K⟩ := h₁
  obtain ⟨d',_,H',_⟩ := h₂
  rw [← hx,ha,hy] at H'
  have Ht := H'.third
  rw [eq_swap (a := N.x) (b := N.a)] at Ht
  refine H.no_more h hi K N.use.red.rev.out H'.lengths.single ?_ (e := s(v,N.x))
    (p := s(v,N.a)) (q := d') ⟨Ht.edge,?_,Ht.triangle,Ht.call,Ht.red⟩
  · rw [eq_swap]
    exact H'.lengths.second
  rw [eq_swap (a := N.x) (b := N.y)]
  exact H'.lengths.gm.symm

end Nomination
end
end Tuza.ColorPlan
