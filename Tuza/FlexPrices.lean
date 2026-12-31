import Tuza.DiscountEstimate
import Tuza.MultiplePrimeFineProvider
import Tuza.MatchedSpoke
import Tuza.PairBlockHeads

/-! # Passing the net price of conditional tickets to the first cover -/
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



def FlexPrices (i : Fin (singleCount F)) (a b d c : ℝ) :=
  ∀ K P (Z : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers Z.red Z.spoke),
    (X.NetClaim K P X.paidSitesAll (X.reserveSelected Z N) (fun _ _ _ _ _ _ => False) i a ∨
     X.FineSweep K P X.paidSitesAll (X.reserveSelected Z N) (fun _ _ _ _ _ _ => False) i a) ∧
    X.HeadPaid K P X.paidSitesAll (X.reserveSelected Z N) true i b ∧
    X.PrimePaid K P X.paidSitesAll (X.reserveSelected Z N) i d ∧
    X.Assisted K P X.paidSitesAll (X.reserveSelected Z N) (releasedEdges C) i c


theorem flex_of_prime {a b d c : ℝ} (H : X.PrimePrices i a b d c) : X.FlexPrices i a b d c := by
  intro K P Z N
  obtain ⟨ha,hb⟩ := H K P Z N
  exact ⟨.inl ha,hb⟩

theorem flex_of_heads {a b c : ℝ} (H : X.HeadPrices i a b c) : X.FlexPrices i a b b c :=
  X.flex_of_prime (X.prime_of_heads H)
end
end Tuza.ColorPlan.RegularIndex
