import Tuza.HeadEstimate
import Tuza.HeadPrime

/-! # Three prices when the second cover grants permissions on heads -/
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




def HeadPrices (i : Fin (singleCount F)) (a b c : ℝ) :=
  ∀ K P (Z : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers Z.red Z.spoke),
    X.NetClaim K P X.paidSitesAll (X.reserveSelected Z N) (fun _ _ _ _ _ _ => False) i a ∧
    X.HeadPaid K P X.paidSitesAll (X.reserveSelected Z N) true i b ∧
    X.Assisted K P X.paidSitesAll (X.reserveSelected Z N) (releasedEdges C) i c

def HeadMix (i : Fin (singleCount F)) (α β z : ℝ) :=
  ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤ z ∧
    (i ∈ X.uSites → 371/4 ≤ a ∧ 371/4 ≤ b ∧ 371/4 ≤ c) ∧
    (i ∉ X.uSites → C.DuoExpensive (X.entry i) → 365/4 ≤ a ∧ 365/4 ≤ b ∧ 365/4 ≤ c) ∧
    (i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) → X.HeadPrices i a b c)

theorem head_three {α β z : ℝ} (hz : 27/4 ≤ z)
    (H : i ∉ X.uSites → ¬C.DuoExpensive (X.entry i) →
      ∃ a b c, (1-α-β)*(a-86) + β*(b-86) + α*(c-86) ≤ z ∧ X.HeadPrices i a b c) :
    X.HeadMix i α β z := by
  by_cases hn : i ∉ X.uSites ∧ ¬C.DuoExpensive (X.entry i)
  · obtain ⟨a,b,c,hp,hq⟩ := H hn.1 hn.2
    exact ⟨a,b,c,hp,fun h => False.elim (hn.1 h),fun _ h => False.elim (hn.2 h),fun _ _ => hq⟩
  exact ⟨371/4,371/4,371/4,by linarith only [hz],by norm_num,by norm_num,
    fun hu hd => False.elim (hn ⟨hu,hd⟩)⟩


theorem equal_heads {a c : ℝ} (H : X.ReservePrices i a a c) : X.HeadPrices i a a c := by
  intro K P Z N
  obtain ⟨ha,_,hc⟩ := H K P Z N
  exact ⟨ha,X.paid_net K P _ _ true ha,hc⟩

include h hi

theorem prime_heads_three (A : C.PrimeRule (X.entry i) T W e f r) :
    X.HeadPrices i (X.shortTarget false i T) (X.shortTarget true i T) 76 := by
  intro K P Z N
  exact ⟨X.paid_free K P _ _ (X.head_prime h hi K P _ _ false A) _ (fun _ _ _ _ _ => id),
    X.head_prime h hi K P _ _ true A, X.prime_covered h hi K P _ _ A⟩

theorem pair_heads_three (hu : i ∈ X.claimPending) (A : C.PatternP (X.entry i) T U)
    (E : OpenTriad G F T) (J : OpenTriad G F U) :
    X.HeadPrices i (X.pairTarget false i T U) (X.pairTarget true i T U) 86 := by
  intro K P Z N
  have hh := (X.outer_supply h hi hu (.inl ⟨_,_,A,E,J⟩) K P Z).2.2
  exact ⟨X.paid_free K P _ _ (X.head_ordinary h hi K P _ _ false A E J) _ (fun _ _ _ _ _ => id),
    X.head_ordinary h hi K P _ _ true A E J,
    X.reserve_assist_sub K P _ Z N (X.reserve_selected Z N) hh⟩

end
end Tuza.ColorPlan.RegularIndex
