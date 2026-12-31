import Tuza.LocalCareAssembly

/-! # Local itemization of the joint price for purchases which can discharge each other's obligations -/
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





def claimTallyPrice (Q : JointDraw V → X.Orders)
    (u : JointDraw V → Draw (ContactIndex V) → C.MarkTally) (w : JointDraw V) : ℝ :=
  𝔼 s, (C.tallyWeight (u w s) + X.totalOrders P (Q w))

def LocalJointClaims (p : ℝ) :=
  ∃ (R : ∀ i, C.TicketSite (X.entry i)) (Q : Fin (singleCount F) → JointDraw V → X.Orders)
    (A : Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → C.MarkBuy)
    (t : Fin (singleCount F) → JointDraw V → Draw (ContactIndex V) → C.MarkTally),
    X.Flat (X.outsiders D) R ∧
    (∀ i ∈ X.outsiders D, ∀ w s, C.MarkBound (A i w s) (t i w s) 21 2) ∧
    (∑ i ∈ X.outsiders D, 𝔼 w, X.claimTallyPrice P (Q i) (t i) w) +
      (∑ i ∈ X.outsiders D, ((R i).fee : ℝ)) ≤ p ∧
    ∀ i ∈ X.outsiders D, ∀ w,
      X.ClaimDraw K D (L w) i (R i) (Q i w) (X.packDraw D fun j => A j w)

include h hi

theorem close_shared_local {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (H : ∀ R : ∀ i, C.TicketSite (X.entry i), X.Flat (X.outsiders D) R →
      X.LocalCarePages P K D L (X.claimList (X.outsiders D) R)
        (p + ∑ i ∈ X.outsiders D, ((R i).fee : ℝ)) 19 (packingNumber G + 2 * D.card))
    (B : X.LocalJointClaims P K D L (∑ i ∈ X.outsiders D, q i)) :
    ∃ Q A u, C.MarkBound A u 21
        (X.fixedTeamTerms + (X.outsiders D).card * 2 + (packingNumber G + 2 * D.card)) ∧
      X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      C.tallyWeight u + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨R,Q,A,t,hf,hl,hp,ha⟩ := B
  obtain ⟨v,hv,ht⟩ := H R hf
  let Fw (w : JointDraw V) := ∑ i ∈ X.outsiders D, X.claimTallyPrice P (Q i) (t i) w
  have hm : (𝔼 w, (Fw w + v w)) ≤ (∑ i ∈ X.outsiders D, q i) + p := by
    unfold Fw
    rw [expect_add_distrib,expect_sum_comm]
    linarith only [hp,hv]
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty hm
  have he : (𝔼 s, ∑ i ∈ X.outsiders D, (C.tallyWeight (t i w s) +
      X.totalOrders P (Q i w))) ≤ Fw w := by
    rw [expect_sum_comm]
    exact le_rfl
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty he
  obtain ⟨W,Y,u,hu,hY,hR,hc⟩ := X.assemble_shared_local h hi P K D (L w) R
    (fun i => Q i w) (fun i => A i w) s (fun i => t i w) (ht w)
    (fun i hi => hl i hi w s) (fun i hi => ha i hi w)
  exact ⟨W,Y,u,hu,hY,hR,by linarith only [hc,hs,hw]⟩

end
end Tuza.ColorPlan.RegularIndex

