import Tuza.SupplyEstimate
import Tuza.SupplyPrime
import Tuza.MultipleReserveMatched
import Tuza.DuoMultipleCases

/-! # The three simultaneous price bounds with basic requests -/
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




def SupplyPrices (i : Fin (singleCount F)) (a b c : ℝ) :=
  ∀ K P (Z : C.KLabels X.shortMembers),
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i a ∧
    X.Assisted K P X.paidSitesAll (X.selectedRule Z) ∅ i b ∧
    X.Assisted K P X.paidSitesAll (X.selectedRule Z) (releasedEdges C) i c

def SupplyMix (i : Fin (singleCount F)) (α β z : ℝ) :=
  ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤ z ∧
    (i ∈ X.uSites → 371/4 ≤ a ∧ 371/4 ≤ b ∧ 371/4 ≤ c) ∧
    (i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ a ∧ 365/4 ≤ b ∧ 365/4 ≤ c) ∧
    (i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) → X.SupplyPrices i a b c)

theorem assist_three {a b : ℝ} (H : X.ThreePrices i a a b) : X.SupplyPrices i a a b := by
  intro K P Z
  obtain ⟨A,_,B⟩ := H K P Z
  exact ⟨A,X.assist_mark K P _ _ A le_rfl,X.assist_shared K P _ _ B⟩

theorem supply_three {α β z : ℝ} (hz : 27/4 ≤ z)
    (H : i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
      ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤ z ∧ X.SupplyPrices i a b c) :
    X.SupplyMix i α β z := by
  by_cases hn : i ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry i)
  · obtain ⟨a,b,c,hp,hq⟩ := H hn.1 hn.2
    exact ⟨a,b,c,hp,fun h => False.elim (hn.1 h),fun _ h => False.elim (hn.2 h),fun _ _ => hq⟩
  exact ⟨371/4,371/4,371/4,by linarith only [hz],by norm_num,by norm_num,
    fun hu hd => False.elim (hn ⟨hu,hd⟩)⟩

include h hi

theorem prime_supply (R : C.PrimeRule (X.entry i) T W e f t) :
    X.SupplyPrices i (397/4) (375/4) 76 :=
  fun K P _ => ⟨X.prime_alone h K P _ _ R,X.assisted_prime h hi K P _ _ R,
    X.prime_covered h hi K P _ _ R⟩

theorem outer_supply (hu : i ∈ X.claimPending) (A : C.OuterDesignations (X.entry i)) :
    X.SupplyPrices i (203/2) 86 86 := by
  have ht := X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hu))
  intro K P Z
  have hh := X.outer_ordinary h hi P X.paidSitesAll (X.selectedRule Z) A (X.all_safe h Z ht)
  exact ⟨X.patterns_direct K P _ _ A,X.assisted_outer h K P _ _ hh,X.assisted_outer h K P _ _ hh⟩

end
end Tuza.ColorPlan.RegularIndex
