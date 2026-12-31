import Tuza.UnsharedSweep

/-! # Fixing the common draw while preserving all individual prices -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

def SweepJoint (p : ℝ) :=
  ∃ (v : CoinSet F) (M : Contract C)
    (R : ∀ i, C.TicketSite (X.entry i)) (Q : Fin (singleCount F) → JointDraw V → X.Orders)
    (A : Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    X.Flat (X.outsiders D) R ∧
    (∑ i ∈ X.outsiders D, 𝔼 w, X.ClaimCost P (Q i) (A i) w) +
      (∑ i ∈ X.outsiders D, ((R i).netFee : ℝ)) ≤ p ∧
    ∀ i ∈ X.outsiders D, ∀ w, X.SweepStep K D L M v i w (R i) (Q i w) (A i w)

theorem contracts_sweep (q : Fin (singleCount F) → ℝ)
    (H : ∀ i ∈ X.outsiders D, X.SweepClaim K P D L M i (q i)) :
    X.SweepJoint P K D L (∑ i ∈ X.outsiders D, q i) := by
  let : ∀ i, Nonempty (C.TicketSite (X.entry i)) :=
    fun i => ⟨TicketSite.nil C (X.entry_single i)⟩
  let : Nonempty X.Orders := ⟨X.noRequests⟩
  unfold SweepClaim at H
  choose! R Q A hp ha hf using H
  have hh := sum_le_sum (s := X.outsiders D) hp
  rw [sum_add_distrib,←expect_sum_comm] at hh
  obtain ⟨v,_,hv⟩ := exists_le_of_expect_le univ_nonempty (le_refl
    (𝔼 v, ∑ i ∈ X.outsiders D, 𝔼 w, X.ClaimCost P (Q i v) (A i v) w))
  exact ⟨v,M,R,fun i => Q i v,fun i => A i v,hf,
    (add_le_add hv le_rfl).trans hh,fun i hi w => ha i hi v w⟩

def swept (v : CoinSet F) (s : Draw (ContactIndex V))
    (A : Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → C.MarkBuy)
    (w : JointDraw V) (i : Fin (singleCount F)) (r : Draw (ContactIndex V)) : C.MarkBuy :=
  if r = X.sweepDraw v s then A i w s else fun _ _ _ => univ

set_option maxHeartbeats 800000 in
theorem sweep_pass (v : CoinSet F) (R : ∀ i, C.TicketSite (X.entry i))
    (Q : Fin (singleCount F) → JointDraw V → X.Orders)
    (A : Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → C.MarkBuy)
    (H : ∀ i ∈ X.outsiders D, ∀ w, X.SweepStep K D L M v i w (R i) (Q i w) (A i w))
    (w : JointDraw V) (s : Draw (ContactIndex V)) :
    ∀ i ∈ X.outsiders D, X.ClaimDraw K D (L w) i (R i) (Q i w)
      (X.packDraw D (X.swept v s A w)) := by
  intro i hi b σ c r T e k I hd hn hh
  have away (j) (hj : j ∈ X.outsiders D) : Disjoint T (X.swept v s A w j r b σ c) :=
    hh.mono_right (subset_biUnion_of_mem
      (fun j : X.outsiders D => X.swept v s A w j r b σ c) (mem_univ ⟨j,hj⟩))
  by_cases he : r = X.sweepDraw v s
  case neg =>
    have ha := away i hi
    rw [swept,ite_eq_right he] at ha
    exact False.elim (disjoint_left.mp ha I.demand_mem (mem_univ _))
  subst r
  simp only [swept,↓reduceIte] at away
  rcases (H i hi w).2 b σ c s T e k I hd hn (away i hi) with ⟨j,hj,hj'⟩|hgood
  · exact False.elim ((H j hj w).1 b σ c s T hj' hn (away j hj))
  exact hgood

include h hi
theorem close_sweep {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.Flat (X.outsiders D) R →
      X.CarePages P K D L (X.claimList (X.outsiders D) R)
        (p + ∑ i ∈ X.outsiders D, ((R i).netFee : ℝ)))
    (B : X.SweepJoint P K D L (∑ i ∈ X.outsiders D, q i)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨u,M,R,Q,A,hf,hp,ha⟩ := B
  obtain ⟨v,hv,ht⟩ := H R hf
  let Fw (w : JointDraw V) := ∑ i ∈ X.outsiders D, X.ClaimCost P (Q i) (A i) w
  have hm : (𝔼 w, (Fw w + v w)) ≤ (∑ i ∈ X.outsiders D, q i) + p := by
    unfold Fw
    rw [expect_add_distrib,expect_sum_comm]
    linarith only [hp,hv]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty hm
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty
    (X.outside_mean P D (fun i => Q i w) (fun i => A i w)).le
  change _ ≤ Fw w at hs
  obtain ⟨W,Y,hY,hR,hc⟩ := X.assemble_shared h hi P K D (L w) R
    (fun i => Q i w) (X.swept u s A w) (X.sweepDraw u s) (ht w)
    (X.sweep_pass K D L M u R Q A ha w s)
  simp only [outsidePrice,swept,↓reduceIte] at hc
  unfold outsidePrice at hs
  exact ⟨W,Y,hY,hR,by linarith only [hc,hs,hw]⟩

end
end Tuza.ColorPlan.RegularIndex
