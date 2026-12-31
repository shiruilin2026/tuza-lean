import Tuza.TeamSelection
import Tuza.MoveSettlement

/-! # Combining the joint scarce, book and regular orders -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (D : Finset (Edges V))
def balanceGap (q : Fin (singleCount F) → ℝ) := ∑ i ∈ X.outsiders D, (q i - 86)
variable (q : Fin (singleCount F) → ℝ)

include h hi

theorem team_count (hd : D ⊆ X.further.image X.entry) :
    X.fixedCost + (∑ i ∈ X.outsiders D, q i) + 86 * D.card =
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.balanceGap D q := by
  have hp := X.fixed_count h hi
  have hc := congrArg (Nat.cast : ℕ → ℝ) (X.outsiders_count D hd)
  rw [Nat.cast_add] at hc
  simp only [routeGap,balanceGap,sum_sub_distrib,sum_const,nsmul_eq_mul] at hp ⊢
  linarith only [hp,hc]

theorem team_solution (K : C.BlockKit) {L : GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.Team K P D L p)
    (Hq : ∀ i ∈ X.outsiders D, X.Contributes P D i (q i)) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.balanceGap D q + p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.paid_team h hi P D K H (q := q)
    Hq
  have ht := X.pool_rest h hi K ha
  have hY : X.outside P (X.asExtra A) + X.totalOrders P Q ≤
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.balanceGap D q +
        p - 86 * D.card := by
    rw [X.outside_mark]
    linarith only [hp,X.team_count h hi D q hd]
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P Q h hi ht
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨X.combined K Q h hi ht w π σ,R,
    fun c _ he hc => mem_union_right _ (hr σ c _ he hc),?_⟩
  have hl := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  unfold totalOrders at hY
  linarith only [h₁,h₂,h₃,hl,hR,hw,hY]

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr

theorem team_estimate (D : Finset (Edges V)) (q : Fin (singleCount (B ∪ O)) → ℝ) {L : ColorPlan.RegularIndex.GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : ∀ K P, X.Team K P D L p)
    (Hq : ∀ P, ∀ i ∈ X.outsiders D, X.Contributes P D i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap D q + p - 86 * D.card := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hw⟩ := X.team_solution N.optimal hi P D q K hd (H K P) (Hq P)
  have hc := N.moved_inequality hb hm K X.moves hi A hA R
  rw [X.changed_count N.optimal] at hc
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  linarith only [hc,hw,hs]

theorem team_total [Nonempty V] (q : Fin (singleCount (B ∪ O)) → ℝ)
    (Hq : ∀ P, ∀ i ∈ X.outsiders X.mainGroup, X.Contributes P X.mainGroup i (q i)) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * X.fanMembers.card ≤
    392 * (packingNumber G : ℝ) + X.balanceGap X.mainGroup q := by
  have ht := N.team_estimate hb hm X hi hr X.mainGroup q X.main_sub
    (fun K P => X.main_group N.optimal hi P K) Hq
  rw [X.main_card,Nat.cast_add,Nat.cast_add] at ht
  linarith only [ht]

end NormalBlocks
end
end Tuza
