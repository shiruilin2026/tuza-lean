import Tuza.PageCases
import Tuza.SharedTicketsDeploy

/-! # A site price including registered tickets and purchases depending on marks -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V}

def TicketSite.fee (R : C.TicketSite S) : ℚ :=
  ∑ j, (R.request j).role.rate

def TicketSite.Due (R : C.TicketSite S) (T : Edges V) (b : Bool) (c : V → Bool) : Prop :=
  ∃ j, T = (R.request j).contact ∧ (R.request j).required b c

namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) (i : Fin (singleCount F))

def MarkDraw (H : GroupLaw V) (i : Fin (singleCount F))
    (R : C.TicketSite (X.entry i)) (Q : X.Orders) (A : Draw (ContactIndex V) → C.MarkBuy) : Prop :=
  ∀ b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A s b σ c) →
    R.Due T b c ∨
      (X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
        if X.Near D i T then b = false ∨ ¬ X.Delegates D H i T else X.grants i T b s))

def MarkPageBill (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, (X.totalOrders P (Q w) + (↑(𝔼 s, markBill (C := C) (A w s)) : ℝ))) + R.fee ≤ p ∧
      (∀ w, X.MarkDraw K D (L w) i R (Q w) (A w)) ∧ (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

end RegularIndex
end
end Tuza.ColorPlan
