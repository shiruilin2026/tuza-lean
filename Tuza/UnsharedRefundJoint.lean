import Tuza.UnsharedRefundAssembly

/-! # Sponsored releases at the common draw -/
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

def SponsorsReleases :=
  ∀ w s b c T, (∃ a ∈ releasedEdges C, a ∈ T) → X.Sponsored D M w s b c T

def RefundJoint (p : ℝ) :=
  ∃ (v : CoinSet F) (M : Contract C)
    (R : ∀ i, C.TicketSite (X.entry i)) (Q : Fin (singleCount F) → JointDraw V → X.Orders)
    (A : Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    X.SponsorsReleases D M ∧
    (∑ i ∈ X.outsiders D, 𝔼 w, X.ClaimCost P (Q i) (A i) w) ≤ p ∧
    ∀ i ∈ X.outsiders D, ∀ w, X.SweepStep K D L M v i w (R i) (Q i w) (A i w)

theorem contracts_refund (q : Fin (singleCount F) → ℝ)
    (hM : X.SponsorsReleases D M)
    (H : ∀ i ∈ X.outsiders D, X.SweepClaim K P D L M i (q i)) :
    X.RefundJoint P K D L (∑ i ∈ X.outsiders D, q i) := by
  let : ∀ i, Nonempty (C.TicketSite (X.entry i)) :=
    fun i => ⟨TicketSite.nil C (X.entry_single i)⟩
  let : Nonempty X.Orders := ⟨X.noRequests⟩
  unfold SweepClaim at H
  choose! R Q A hp ha _ using H
  have hh := sum_le_sum (s := X.outsiders D) (fun i hi =>
    (le_add_of_nonneg_right ((Rat.cast_nonneg (K := ℝ)).mpr (refund_nonneg (R i)))).trans (hp i hi))
  rw [←expect_sum_comm] at hh
  obtain ⟨v,_,hv⟩ := exists_le_of_expect_le univ_nonempty (le_refl
    (𝔼 v, ∑ i ∈ X.outsiders D, 𝔼 w, X.ClaimCost P (Q i v) (A i v) w))
  exact ⟨v,M,R,fun i => Q i v,fun i => A i v,hM,
    hv.trans hh,fun i hi w => ha i hi v w⟩

include h hi
theorem close_refund {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.RefundPages P K D L (X.claimList (X.outsiders D) R) p)
    (B : X.RefundJoint P K D L (∑ i ∈ X.outsiders D, q i)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨u,M,R,Q,A,hM,hp,ha⟩ := B
  obtain ⟨v,hv,ht⟩ := H R
  let Fw (w : JointDraw V) := ∑ i ∈ X.outsiders D, X.ClaimCost P (Q i) (A i) w
  have hm : (𝔼 w, (Fw w + v w)) ≤ (∑ i ∈ X.outsiders D, q i) + p := by
    unfold Fw
    rw [expect_add_distrib,expect_sum_comm]
    linarith only [hp,hv]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty hm
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty
    (X.outside_mean P D (fun i => Q i w) (fun i => A i w)).le
  change _ ≤ Fw w at hs
  have hZ : SupportsReleases K (X.packDraw D (X.swept u s A w) (X.sweepDraw u s)) := by
    intro b σ c T ht hn hd
    obtain ⟨i,hi',hmi⟩ := hM w s b c T ht
    have hd' := hd.mono_right (subset_biUnion_of_mem (fun j : X.outsiders D =>
      X.swept u s A w j (X.sweepDraw u s) b σ c) (mem_univ ⟨i,hi'⟩))
    simp only [swept,↓reduceIte] at hd'
    exact (ha i hi' w).1 b σ c s T hmi hn hd'
  obtain ⟨W,Y,hY,hR,hc⟩ := X.assemble_refund h hi P K D (L w) R
    (fun i => Q i w) (X.swept u s A w) (X.sweepDraw u s) (ht w) hZ
    (X.sweep_pass K D L M u R Q A ha w s)
  simp only [outsidePrice,swept,↓reduceIte] at hc
  unfold outsidePrice at hs
  exact ⟨W,Y,hY,hR,by linarith only [hc,hs,hw]⟩

end
end Tuza.ColorPlan.RegularIndex
