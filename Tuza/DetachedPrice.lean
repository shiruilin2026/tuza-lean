import Tuza.Detached

/-! # Applying the smaller price outside the actual anchoring triangles -/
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



def edgeUnits (i : Fin (singleCount F)) : ℕ :=
  if IsAnchor G (X.entry i) then X.fallbackUnits i else min 62 (X.fallbackUnits i)

theorem edge_le (i) : X.edgeUnits i ≤ X.fallbackUnits i := by
  unfold edgeUnits
  split
  · exact le_rfl
  exact min_le_right _ _

variable [Nonempty V] {E : Finset (Edges V)}

def edgeDebit (i : Fin (singleCount F)) :=
  min (X.poolPrice X.paidSitesAll i - 86) ((X.edgeUnits i : ℝ)/4)

def edgeCharge (i : Fin (singleCount F)) :=
  if i ∈ X.outstanding then 86 + X.edgeDebit i else X.jointPrice i

include h hi in
theorem edge_prices (Z : C.KLabels X.shortMembers)
    (ho : i ∈ X.outsiders X.paidSitesAll) :
    X.LocalMarkClaim P K X.paidSitesAll (X.selectedRule Z) i (X.edgeCharge i) := by
  have hb := X.joint_prices h hi P K Z ho
  unfold edgeCharge
  split
  · rename_i hu
    rw [X.outstanding_price hu] at hb
    unfold edgeDebit
    rcases le_total (X.poolPrice X.paidSitesAll i - 86) ((X.edgeUnits i : ℝ)/4) with hl|hl
    · rw [min_eq_left hl,add_sub_cancel]
      exact hb
    rw [min_eq_right hl]
    have H := X.local_fallback h hi K P Z hu
    unfold edgeUnits
    split
    · exact H
    rename_i hn
    rcases le_total 62 (X.fallbackUnits i) with le|le
    · rw [min_eq_left le]
      exact (X.detached_payment h hi hn K P _ _
        (X.local_claim_pending_sub (X.outstanding_local hu))).mono (by norm_num)
    rwa [min_eq_right le]
  exact hb

def edgeAfter21 (E : Finset (Edges V)) := ∑ i ∈ X.openClaims E, X.edgeDebit i
def edgeTotal (E : Finset (Edges V)) := ∑ i ∈ X.openClaims E, X.edgeUnits i

omit [Nonempty V] in
theorem edge_bound21 (E : Finset (Edges V)) :
    4 * X.edgeAfter21 E ≤ X.edgeTotal E ∧
    X.edgeTotal E ≤ 120 * (X.openClaims E).card := by
  constructor
  · rw [edgeAfter21,edgeTotal,mul_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => by
      linarith only [show X.edgeDebit i ≤ (X.edgeUnits i : ℝ)/4 from min_le_right _ _]
  simpa [edgeTotal,mul_comm] using sum_le_sum (s := X.openClaims E)
    (f := X.edgeUnits) (g := fun _ => 120) (fun i _ => (X.edge_le i).trans (X.fallback_cap i))

variable (he : X.lateClients ⊆ E)
include he


theorem edge_balance21 :
    X.balanceGap (X.totalAfter21 E) X.edgeCharge + X.openClaimsGap E =
    X.balanceGap (X.totalAfter21 E) X.jointPrice + X.edgeAfter21 E := by
  have hs : X.openClaims E ⊆ X.outsiders (X.totalAfter21 E) := by
    rw [X.otherAfter21]
    intro i hu
    have hm := X.outstanding_out (X.after_outstanding21 he hu)
    rw [X.otherAfter21] at hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp (X.openClaims_after E hu)).2⟩
  have h₁ : ∀ i ∈ X.outsiders (X.totalAfter21 E) \ X.openClaims E,
      X.edgeCharge i - 86 = X.jointPrice i - 86 := by
    intro i hi
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hi
    rw [X.otherAfter21] at ho
    have hm : i ∉ X.outstanding := by
      intro hh
      obtain ⟨hu,hc⟩ := mem_sdiff.mp hh
      refine hn (mem_sdiff.mpr ⟨hu,fun h => ?_⟩)
      rcases mem_union.mp h with h|h
      · exact hc (mem_union_left _ h)
      exact (mem_filter.mp ho).2 (mem_filter.mp h).2
    rw [edgeCharge,ite_eq_right hm]
  have h₂ : ∀ i ∈ X.openClaims E, X.edgeCharge i - 86 = X.edgeDebit i :=
    fun i hi => by simp [edgeCharge,X.after_outstanding21 he hi]
  have h₃ : ∀ i ∈ X.openClaims E, X.jointPrice i - 86 = X.poolPrice X.paidSitesAll i - 86 :=
    fun i hi => by rw [X.outstanding_price (X.after_outstanding21 he hi)]
  rw [balanceGap,balanceGap,← sum_sdiff (f := fun i => X.edgeCharge i - 86) hs,
    ← sum_sdiff (f := fun i => X.jointPrice i - 86) hs,
    sum_congr rfl h₁,sum_congr rfl h₂,sum_congr rfl h₃]
  unfold edgeAfter21 openClaimsGap
  ring

variable {X} {I J : Type*} [Fintype I] [Fintype J] {δ : ℝ}

include h hi in
theorem Registered21.edge_solution (A : X.Registered21 E δ I J)
    (hd : E ⊆ X.pendingOutside19.image X.entry) (P : X.Plans) (K : C.BlockKit) :
    ∃ (B : C.Corrections K) (R : Repairs G F), B.Buys X.moveReds ∧
      Cut.IntegerBill 21 (5 * packingNumber G) (fun x => B.count true (Cut.color x)) ∧
      B.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
        3/2 * X.fanMembers.card + 4 * X.zSites19.card + 21/2 * X.dSites19.card +
        δ + 10 * (X.discounted E).card ≤
       86 * (singleCount F : ℝ) + (X.edgeAfter21 E + 14 * C.release.card +
         30 * X.moveSites.card) + 44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Y,L',U,q,n,hy,ha,hs,hn,hq⟩ := A
  obtain ⟨M⟩ := X.choose_K
  let L : C.KLabels X.shortMembers :=
    ⟨M.red, M.spoke, M.short, M.long, fun S hs => M.valid S (mem_sdiff.mp hs).1⟩
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.paidSitesAll := by
    rw [X.wide_unselected E hd]
    exact sdiff_subset
  have H := X.collect_local_claims P K (X.totalAfter21 E) (X.selectedRule L)
    (q := X.edgeCharge)
    (fun i hu => X.claim_expand h P K L (X.edge_prices h hi K P L (ho hu)))
  obtain ⟨A,R,hA,hl,hp⟩ := X.shared_solution_local h hi P K (X.totalAfter21 E)
    (X.selectedRule L) (q := X.edgeCharge) (X.wideSub19 E hd)
    (fun R' HF => X.unified_mixed_full h hi P K R' Y L' hy E hd ha hs hn hq L HF) H
  refine ⟨A,R,hA,hl,?_⟩
  unfold mainPrice at hp
  rw [X.wideCard19 E hd,X.totalCard19,X.all_card,X.main_card,
    X.cardZ19,X.cardD19] at hp
  simp only [Nat.cast_add] at hp
  linarith only [hp,X.edge_balance21 he,X.wide_shortfall19 h hi E hd]

end
end Tuza.ColorPlan.RegularIndex

