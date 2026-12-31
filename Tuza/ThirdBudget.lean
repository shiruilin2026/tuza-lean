import Tuza.ThirdBits

/-! # The net long-demand bill with an independent permission (§17)

A request is a fixed partner-edge test. A permission depends on an
auxiliary finite random coordinate only. Nothing requires independence
between permissions on different demands.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits (bit halfPow halfPow_succ halfPow_anti halfPow_nonneg requestNet requestNet_le_bounded multiple_high third_demand)
open Tuza.Tickets
open scoped Classical BigOperators
noncomputable section
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def longTake (e : Sym2 V) (A : Finset (Sym2 V)) : Event V :=
  fun c => ∃ a ∈ A, Simultaneous c e a

theorem longTake_bound (h : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (D : C.Tests e T) :
    mass (longTake e T) ≤ 1/2 - halfPow (T.card + 1) := by
  have heq : mass (longTake e T) + mass (Pass e T) = 1/2 := by
    have hp := Tickets.partition (Tuza.Requests.crossing e)
      (fun c => ∃ a ∈ T, Cut.same c a = false)
    have hi : (fun c => Tuza.Requests.crossing e c ∧ (∃ a ∈ T, Cut.same c a = false)) =
        longTake e T := by
      ext c
      constructor
      · rintro ⟨hc,a,ha,hc'⟩
        exact ⟨a,ha,hc,hc'⟩
      rintro ⟨a,ha,hc,hc'⟩
      exact ⟨hc,a,ha,hc'⟩
    have hj : (fun c => Tuza.Requests.crossing e c ∧ ¬(∃ a ∈ T, Cut.same c a = false)) =
        Pass e T := by ext c; simp [Tuza.Requests.crossing,Pass]
    rw [hi,hj] at hp
    rw [hp]
    induction e using Sym2.ind with | h u v =>
    exact Tuza.Requests.cross_mean (show G.Adj u v from he).ne.symm
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (D.chance h he)).trans heq.le)

theorem longTake_net (h : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (D : C.Tests e T) : 72 * mass (longTake e T) - 39/4 * T.card ≤ 33/4 := by
  have hc := longTake_bound h he D
  rw [halfPow_succ] at hc
  refine le_trans ?_ ((requestNet_le_bounded (by norm_num : (0 : ℚ) ≤ 1)
    (39/4) T.card).trans (multiple_high _))
  unfold requestNet
  linarith

def permittedTake (e f : Sym2 V) (A : Finset (Sym2 V)) (permit : Ω → Prop) (ω : Ω) : Event V :=
  longTake e (if permit ω then A else insert f A)

omit [Fintype Ω] [Nonempty Ω] [Fintype V] in
theorem permittedTake_iff (permit : Ω → Prop) (ω : Ω) (c : V → Bool) :
    permittedTake e f T permit ω c ↔
    longTake e T c ∨ (¬permit ω ∧ Simultaneous c e f) := by
  by_cases hh : permit ω <;> simp [permittedTake,longTake,hh,or_comm]

theorem permittedTake_net (h : IsFeasible (triangles G) F) (he : e ∈ G.edgeSet)
    (D : C.Tests e T) (L : C.Trial e f) (permit : Ω → Prop)
    (hp : 1/2 ≤ 𝔼 ω, bit (permit ω)) :
    72 * (𝔼 ω, mass (permittedTake e f T permit ω)) - 39/4 * T.card ≤ 51/4 := by
  have hc := longTake_bound h he D
  rw [halfPow_succ] at hc
  have hi := longTake_bound h he (D.insert L)
  have hk := halfPow_anti (Nat.succ_le_succ (card_insert_le f T))
  rw [halfPow_succ (T.card + 1),halfPow_succ T.card] at hk
  have hP : (𝔼 ω, mass (permittedTake e f T permit ω)) ≤
      𝔼 ω, (1/2 - halfPow T.card / 4 - bit (permit ω) * (halfPow T.card / 4)) := by
    apply expect_le_expect
    intro ω _
    by_cases hh : permit ω <;> simp only [permittedTake,hh,↓reduceIte] <;>
      norm_num <;> linarith
  rw [expect_sub_distrib,Fintype.expect_const,← expect_mul] at hP
  have hmp := mul_le_mul_of_nonneg_right hp (div_nonneg (halfPow_nonneg T.card) (by norm_num : (0:ℚ) ≤ 4))
  have hnet := (requestNet_le_bounded (by norm_num : (0 : ℚ) ≤ 3/4) (39/4) T.card)
  unfold requestNet at hnet
  linarith only [hP,hmp,hnet,third_demand T.card]

namespace SharedR
variable (A : C.SharedR u v x w y z d l)
include A

theorem long_trial (hf : IsFeasible (triangles G) F) : C.Trial s(u,v) s(u,w) :=
  ⟨C.single_edge_blue hf A.join.right A.join.second,_,.inl A.join.outer,A.join.contact⟩

include h in
theorem long_budget (D : C.Tests s(u,v) T) (permit : Ω → Prop)
    (hp : 1/2 ≤ 𝔼 ω, bit (permit ω)) :
    72 * (𝔼 ω, mass (permittedTake s(u,v) s(u,w) T permit ω)) - 39/4 * T.card ≤ 51/4 :=
  permittedTake_net h.feasible (triangle_subset_edges G A.join.contact (by simp))
    D (A.long_trial h.feasible) permit hp

end SharedR
end
end Tuza.ColorPlan
