import Tuza.ProviderBound

/-! # Using one long designation at M without relying on any short designation -/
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



include h hi

theorem fine_m (A : C.PatternM (X.entry i) T U W Z e r) (H : C.AtM (X.entry i) e)
    (B : X.FullOffer D L i) : X.MarkClaim K P D L i (177/2) := by
  have hW : W ∈ C.basicTriangles e := by rw [A.lists]; simp
  have h₁ := X.M_indispensable h hi H hW
  obtain ⟨Q,hQ,hw⟩ := X.designation_order h hi P i W false
  let R : JointDraw V → Consent (ContactIndex V) V :=
    fun w T b s => X.outerJoint D L i Q w T b s ∧ b = true
  let N := noneAllowed (ContactIndex V)
  have hs := X.joint_gain D L (B H hW)
  obtain ⟨M,hM,hc⟩ := A.conditional_cost h R (fun _ => N) (X.jointGate D L i W)
    (fun _ => N) (α := -5/2) (β := X.designationFee i W false) (γ := 0)
    (fun _ _ _ h => False.elim h)
    (fun _ _ hg => ⟨.inr ⟨hw true (.inr rfl),h₁,rfl,hg⟩,rfl⟩)
    (fun _ _ hh => False.elim hh)
    (by
      rw [Fintype.expect_const,Fintype.expect_const]
      unfold HeadSaving at hs
      linarith only [hs, units_nonneg N,units_nonneg (onHeads N)])
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => Q,fun w s b _ c => M w b s c,?_,?_,?_⟩
  · simp only [TicketSite.nil_fee,Rat.cast_zero,add_zero,mark_splits,expect_add_distrib,
      Fintype.expect_const]
    have hM' := (Rat.cast_le (K := ℝ)).mpr hM
    push_cast at hQ hM'
    have hp : X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (M w)) : ℝ) ≤ 177/2 := by
      linarith only [hQ,hM']
    simpa [Fintype.expect_eq_sum_div_card] using hp
  · intro w b σ c s T e k I hd hn hh
    obtain ⟨hp,hg,rfl⟩ := hc w K b σ c s T e k I hn hh
    exact .inr (.inr ((X.outer_obligation h D L I hp hg).resolve_left
      (fun h => Bool.false_ne_true h.1.symm)))
  exact fun j => False.elim (notMem_empty _ j.property)

theorem fine_light (hu : i ∈ X.claimPending) (A : C.OuterDesignations (X.entry i))
    (hn : ¬∃ T U, C.PatternP (X.entry i) T U ∧ OpenTriad G F T ∧ OpenTriad G F U) :
    X.HeadPrices i (177/2) (177/2) (177/2) := by
  apply X.equal_heads
  apply X.reserve_of_supply
  apply X.assist_three
  apply X.direct_three
  intro K P Z
  rcases A with hp|⟨T,H,_⟩|⟨_,_,_,_,_,_,H,A,_⟩
  · exact False.elim (hn hp)
  · exact X.no_consent K P _ _ (H.pay (fun _ => noneAllowed _) (u := -11/2)
      (by rw [units_none]; norm_num)) (by norm_num)
  exact X.fine_m h hi K P _ _ H A (X.all_safe h Z (X.supply_out hu))

end
end Tuza.ColorPlan.RegularIndex
