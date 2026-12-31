import Tuza.TicketPair

/-! # Exact prices for paired requests

The collective rule pays once on activation. In a mixed pair a
common edge protects both local contacts. Two individuals require
one extra purchase only when neither addition is active.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open Tuza.Credits (halfPow)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {r u w v z y d : V} {t t' : Bool} {e f e' f' : Sym2 V}

def joint (r u w : V) (c : V → Bool) := Simultaneous c s(r,u) s(r,w)

omit [Fintype V] [DecidableEq V] in
theorem joint_swap (r u w : V) : joint r u w = joint r w u := by
  ext
  exact and_comm

omit [Fintype V] [DecidableEq V] in
theorem joint_spin (r u w : V) (c : V → Bool) :
    joint r u w c ↔ spin r u false c ∧ spin r w false c := by
  simp only [joint,Simultaneous,Cut.same_mk,spin]
  cases c r <;> cases c u <;> cases c w <;> decide

omit [Fintype V] in
theorem joint_fixed (hr : y ≠ r) (hu : y ≠ u) (hw : y ≠ w) : Fixed y (joint r u w) := by
  intro c
  rw [joint_spin,joint_spin]
  exact and_congr (spin_fixed hr hu c) (spin_fixed hr hw c)

theorem joint_mass (hu : u ≠ r) (hw : w ≠ r) (hne : u ≠ w) :
    mass (joint r u w) = 1/4 := by
  have hh := all_spins r {u,w} (fun _ => false) (by simp [hu.symm,hw.symm])
  rw [card_pair hne] at hh
  norm_num [mass,joint_spin,halfPow] at hh ⊢
  exact hh

namespace PairSide
variable (A : C.PairSide r u w v y t e f)
include A

theorem share (h : IsFeasible (triangles G) F) :
    ∃ T ∈ C.baseTriangles e, f ∈ T ∧ ∃ g ∈ tri r u w, g ∈ T := by
  cases A with
  | left _ H =>
    exact ⟨_,H.contact h,by simp [tri],s(r,u),by simp [tri],tip_edge _ _ _⟩
  | right _ H =>
    have ht := H.contact h
    rw [eq_swap (a := u) (b := r)] at ht
    exact ⟨_,ht,by simp [tri],s(r,u),by simp [tri],by simpa [eq_swap (a := u) (b := r)] using
      (tip_edge u y r)⟩
  | shared H =>
    exact ⟨_,H.contact h,by simp [tri],s(u,w),by simp [tri],by rw [eq_swap]; simp [tri]⟩

theorem mass_addition (h : IsFeasible (triangles G) F) :
    mass (fun c => Simultaneous c e f) = 1/4 := by
  cases A with
  | left _ H => exact joint_mass (H.distinct h).1 (H.base.adj h).ne.symm (H.distinct h).2
  | right _ H =>
    rw [eq_swap (a := r) (b := u)]
    exact joint_mass (H.distinct h).1 (H.base.adj h).ne.symm (H.distinct h).2
  | shared H => exact joint_mass (H.distinct h).1 (H.base.adj h).ne.symm (H.distinct h).2

theorem test (c : V → Bool) (hc : joint r u w c) :
    Simultaneous c e f ↔ spin r y t c := by
  rw [joint_spin] at hc
  unfold spin at hc
  cases A <;> simp only [Simultaneous,Cut.same_mk,spin]
  · cases hr : c r <;> cases hu : c u <;> cases c y <;> simp [hr,hu] at hc ⊢
  · cases hr : c r <;> cases hu : c u <;> cases c y <;> simp [hr,hu] at hc ⊢
  cases hr : c r <;> cases hu : c u <;> cases hw : c w <;> cases c v <;>
    simp [hr,hu,hw] at hc ⊢

end PairSide

namespace RequestPair
variable (R : C.RequestPair r u w v z) (h : IsOptimal (triangles G) F)
    (A : C.PairSide r u w v y t e f) (B : C.PairSide r w u z d t' e' f')
include h R

theorem activation_mass : mass (joint r u w) = 1/4 :=
  joint_mass (R.demand.adj h.feasible).ne.symm (R.swap.demand.adj h.feasible).ne.symm R.red.adj.ne

theorem collective_price : 116 * mass (joint r u w) = 29/2 + 29/2 := by
  rw [R.activation_mass h]
  norm_num

include A

theorem extra_mass : mass (fun c => joint r u w c ∧ ¬Simultaneous c e f) = 1/8 := by
  obtain ⟨hr,hu,hw,_⟩ := R.outside A h.feasible
  have he : (fun c => joint r u w c ∧ ¬Simultaneous c e f) =
      fun c => joint r u w c ∧ spin r y (!t) c := by
    ext c
    exact and_congr_right fun hc => (not_congr (A.test c hc)).trans (neg_spin c).symm
  rw [he,spin_half (joint_fixed hr hu hw) hr,R.activation_mass h]
  norm_num

theorem mixed_price :
    116 * mass (fun c => Simultaneous c e f ∨ joint r u w c) - 29/2 = 29 := by
  have hm := partition (fun c => Simultaneous c e f ∨ joint r u w c) (fun c => Simultaneous c e f)
  have h₁ : (fun c => (Simultaneous c e f ∨ joint r u w c) ∧ Simultaneous c e f) =
      (fun c => Simultaneous c e f) := by ext; tauto
  have h₂ : (fun c => (Simultaneous c e f ∨ joint r u w c) ∧ ¬Simultaneous c e f) =
      (fun c => joint r u w c ∧ ¬Simultaneous c e f) := by ext; tauto
  rw [h₁,h₂,R.extra_mass h A,A.mass_addition h.feasible] at hm
  linarith only [hm]

include B

theorem neither : mass (fun c => (joint r u w c ∧ ¬Simultaneous c e f) ∧
      ¬Simultaneous c e' f') = 1/16 := by
  obtain ⟨hr,hu,hw,_⟩ := R.swap.outside B h.feasible
  have hd := (R.fresh A B h).symm
  have hu' : Fixed d (fun c => joint r u w c ∧ ¬Simultaneous c e f) := by
    intro c
    have hj := joint_fixed hr hw hu c
    dsimp only
    by_cases hp : joint r u w c
    · rw [A.test _ (hj.mpr hp),A.test _ hp,spin_fixed hr hd,hj]
    simp [hj,hp]
  have he : (fun c => (joint r u w c ∧ ¬Simultaneous c e f) ∧ ¬Simultaneous c e' f') =
      fun c => (joint r u w c ∧ ¬Simultaneous c e f) ∧ spin r d (!t') c := by
    ext c
    refine and_congr_right fun hc => ?_
    rw [B.test c (by rw [joint_swap]; exact hc.1),neg_spin]
  rw [he,spin_half hu' hr,R.extra_mass h A]
  norm_num

theorem individual_price :
    116 * mass (fun c => Simultaneous c e f) +
      116/2 * mass (fun c => (joint r u w c ∧ ¬Simultaneous c e f) ∧ ¬Simultaneous c e' f') =
      261/8 := by
  rw [A.mass_addition h.feasible,R.neither h A B]
  norm_num

end RequestPair
end
end Tuza.ColorPlan
