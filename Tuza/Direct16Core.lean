import Tuza.Direct16Terms

/-! ## §16. Add the designated heads payments to the local ticket and tails purchase. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


def reserve16 : ℚ :=
  if A.joint16 then 49/2 else ∑ T ∈ A.ask16, A.limit16 T

variable (gates : Head16 V) (debit : Edges V → ℚ) (I : Finset (Edges V))

/-- Deterministic part, before the heads permissions are sampled. -/
structure Core16 where
  site : C.TicketSite (X.entry i)
  roles : site.DuoRoles
  orders : X.Orders
  buy : C.MarkBuy
  tally : C.MarkTally
  bound : C.MarkBound buy tally 21 2
  cost : C.tallyWeight tally + X.totalOrders P orders +
    (site.fee : ℝ) + (A.reserve16 : ℝ) ≤ 86 + 39/4 * I.card
  own : ∀ σ c, ∀ e ∈ buy true σ c, e ∈ X.entry i ∨ e ∉ extended G F
  cover : ∀ b σ c T e k, C.Incidence (X.entry i) T e k →
    ¬K.secured b σ c T → Disjoint T (buy b σ c) →
    site.Due T b c ∨ b = true ∧ T ∉ I ∧
      (T ∈ A.ask16 ∨ T ∈ A.receive16 ∧ (X.ToRegular i T → X.fulfills i T orders b))

/-- Heads payments and regular orders for the designated contacts. -/
structure Chosen16 where
  orders : X.Orders
  buy : JointDraw V → Coin V → C.MarkBuy
  tally : JointDraw V → Coin V → C.MarkTally
  bound : ∀ w s, C.MarkBound (buy w s) (tally w s) 21 2
  cost : (𝔼 w, 𝔼 s, C.tallyWeight (tally w s)) + X.totalOrders P orders +
    ((∑ T ∈ A.ask16, debit T : ℚ) : ℝ) ≤ (A.reserve16 : ℝ)
  own : ∀ w s σ c, ∀ e ∈ buy w s true σ c, e ∈ X.entry i
  regular : ∀ T ∈ A.ask16, X.fulfills i T orders true
  cover : ∀ w s σ c T, T ∈ A.ask16 → ¬K.secured true σ c T →
    Disjoint T (buy w s true σ c) → ¬ gates T w s

variable {A K P I gates debit}

open Draft14 (merge merge_cost)

def Core16.finish (D : A.Core16 K P I) (H : A.Chosen16 K P gates debit) :
    A.Receipt16 K P gates debit I where
  site := D.site
  roles := D.roles
  orders := merge X D.orders H.orders
  buy w s b σ c := D.buy b σ c ∪ H.buy w s b σ c
  tally w s b σ c := D.tally b σ c + H.tally w s b σ c
  bound w s := (D.bound.union (H.bound w s)).relax (le_refl _) (by norm_num)
  cost := by
    simp only [C.tally_add,expect_add_distrib,Fintype.expect_const]
    linarith only [D.cost,H.cost,merge_cost X P D.orders H.orders]
  own w s σ c e he := (mem_union.mp he).elim (D.own σ c e)
    (fun hr => .inl (H.own w s σ c e hr))
  cover w s b σ c T e k Ht hn hd := by
    obtain ⟨hd₁,hd₂⟩ := disjoint_union_right.mp hd
    rcases D.cover b σ c T e k Ht hn hd₁ with hq|⟨rfl,hi',ht⟩
    · exact .inl hq
    refine .inr ⟨rfl,hi',?_⟩
    by_cases hr : X.ToRegular i T
    · refine .inl ⟨hr,?_⟩
      rcases ht with ha|⟨_,ht⟩
      · exact X.fulfill_lift (B := fun b : Bool => if b then D.orders else H.orders) false
          (H.regular T ha)
      exact X.fulfill_lift (B := fun b : Bool => if b then D.orders else H.orders) true (ht hr)
    refine .inr ⟨hr,?_⟩
    rcases ht with ha|⟨ht,_⟩
    · exact .inr ⟨ha,H.cover w s σ c T ha hn hd₂⟩
    exact .inl ht


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
