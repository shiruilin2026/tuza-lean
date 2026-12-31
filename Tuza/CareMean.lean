import Tuza.CareAssembly

/-! # Fixing all the auxiliary choices with the joint ticket fee charged once -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
variable (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (H : GroupLaw V)




abbrev ClaimCost (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy) (w : JointDraw V) :=
  X.totalOrders P (Q w) + ((𝔼 s, markBill (C := C) (A w s) : ℚ) : ℝ)

theorem outside_mean (Q : Fin (singleCount F) → X.Orders)
    (A : Fin (singleCount F) → Draw (ContactIndex V) → C.MarkBuy) :
    (𝔼 s, X.outsidePrice P D Q A s) =
    ∑ i ∈ X.outsiders D, (X.totalOrders P (Q i) +
      ((𝔼 s, markBill (C := C) (A i s) : ℚ) : ℝ)) := by
  unfold outsidePrice
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_add_distrib,Fintype.expect_const]
  simp [Fintype.expect_eq_sum_div_card]

include h hi

theorem close_marked {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.Flat (X.outsiders D) R →
      X.CarePages P K D L (X.claimList (X.outsiders D) R)
        (p + ∑ i ∈ X.outsiders D, ((R i).fee : ℝ)))
    (B : ∀ i ∈ X.outsiders D, X.MarkClaim K P D L i (q i)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  let : ∀ i, Nonempty (C.TicketSite (X.entry i)) :=
    fun i => ⟨TicketSite.nil C (X.entry_single i)⟩
  let : Nonempty X.Orders := ⟨X.noRequests⟩
  unfold MarkClaim at B
  choose! R Q A hp ha hf using B
  obtain ⟨v,hv,ht⟩ := H R hf
  let Fw (w : JointDraw V) := ∑ i ∈ X.outsiders D, X.ClaimCost P (Q i) (A i) w
  have hm : (𝔼 w, (Fw w + v w)) ≤ (∑ i ∈ X.outsiders D, q i) + p := by
    unfold Fw
    rw [expect_add_distrib,expect_sum_comm]
    have he := sum_le_sum hp
    rw [sum_add_distrib] at he
    unfold ClaimCost
    linarith only [he,hv]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty hm
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty
    (X.outside_mean P D (fun i => Q i w) (fun i => A i w)).le
  change _ ≤ Fw w at hs
  obtain ⟨W,Y,hY,hR,hc⟩ := X.assemble_claim h hi P K D (L w) R
    (fun i => Q i w) (fun i => A i w) s (ht w) (fun i hi => ha i hi w)
  exact ⟨W,Y,hY,hR,by linarith only [hc,hs,hw]⟩

end
end Tuza.ColorPlan.RegularIndex
