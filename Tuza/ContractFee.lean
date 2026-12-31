import Tuza.ContractPair

/-! # A reduced fee for uses requiring the base on heads alone -/
namespace Tuza.ColorPlan
open Finset FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V}

def TicketSite.lightCount (R : C.TicketSite S) : ℚ :=
  ∑ j, if (R.request j).role = .light then 1 else 0

def TicketSite.netFee (R : C.TicketSite S) : ℚ := R.fee - 1/4 * R.lightCount

theorem TicketSite.net_le (R : C.TicketSite S) : R.netFee ≤ R.fee := by
  unfold netFee lightCount
  exact sub_le_self _ (by positivity)

theorem TicketSite.light_net (R : C.TicketSite S) (H : R.DuoRoles)
    (hc : R.contacts = {T}) (he : R.fee = 27/4) : R.netFee = 13/2 := by
  have hn : Fintype.card R.contacts = 1 := by simp [hc]
  obtain ⟨u,hu⟩ := Fintype.card_eq_one_iff.mp hn
  have hf : (R.request u).role.rate = 27/4 := by
    rw [fee,sum_eq_single u] at he
    · exact he
    · intro j _ hj
      exact False.elim (hj (hu _))
    · simp
  have hl : (R.request u).role = .light :=
    (H u).1.resolve_right (fun hh => by rw [hh] at hf; norm_num [TicketRole.rate] at hf)
  have hc' : R.lightCount = 1 := by
    rw [lightCount,sum_eq_single u]
    · simp [hl]
    · intro j _ hj
      exact False.elim (hj (hu _))
    · simp
  rw [netFee,he,hc']
  norm_num

end
end Tuza.ColorPlan

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


variable (M : Contract C)

def NetClaim (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, X.ClaimCost P Q A w) + R.netFee ≤ p ∧
      (∀ w, X.ContractDraw K D L M i w R (Q w) (A w)) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem contract_net {z : ℝ} (H : X.ContractClaim K P D L M i z) : X.NetClaim K P D L M i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  exact ⟨R,Q,A,(add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans hq,hA,hR⟩

end
end Tuza.ColorPlan.RegularIndex

