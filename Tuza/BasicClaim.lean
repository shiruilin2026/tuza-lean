import Tuza.MarkEmbed

/-! # Allowing the opposite end to recover a basic contact on tails -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V}

def BasicClaim (C : ColorPlan G F) (b : Bool) (T : Edges V) :=
  b = false ∧ ∃ a : C.scarceSites, ∃ e k, C.Incidence a.val T e k ∧ C.BasicKey e k

namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) (i : Fin (singleCount F))

def ClaimDraw (H : GroupLaw V) (i : Fin (singleCount F))
    (R : C.TicketSite (X.entry i)) (Q : X.Orders) (A : Draw (ContactIndex V) → C.MarkBuy) : Prop :=
  ∀ b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A s b σ c) →
    C.BasicClaim b T ∨ R.Due T b c ∨
      (X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
        if X.Near D i T then b = false ∨ ¬ X.Delegates D H i T else X.grants i T b s))

def MarkClaim (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, (X.totalOrders P (Q w) + (↑(𝔼 s, markBill (C := C) (A w s)) : ℝ))) + R.fee ≤ p ∧
      (∀ w, X.ClaimDraw K D (L w) i R (Q w) (A w)) ∧ (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem claim_mark {i : Fin (singleCount F)} {p : ℝ} (A : X.MarkPageBill K P D L i p) :
    X.MarkClaim K P D L i p := by
  obtain ⟨R,Q,B,hq,hB,hR⟩ := A
  exact ⟨R,Q,B,hq,fun w b σ c s T e k I hd hn hu => .inr (hB w b σ c s T e k I hd hn hu),hR⟩

end RegularIndex
end
end Tuza.ColorPlan
