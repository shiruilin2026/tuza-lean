import Tuza.UnsharedTie

/-! # The price of a full independent draw is unchanged at every outside observer -/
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

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

def Stationary (M : Contract C) :=
  ∀ i w s t b c T, M i w s b c T → M i w t b c T

def SweepStep (v : CoinSet F) (i : Fin (singleCount F)) (w : JointDraw V)
    (R : C.TicketSite (X.entry i)) (Q : X.Orders) (A : Draw (ContactIndex V) → C.MarkBuy) : Prop :=
  (∀ b σ c s T, M i w s b c T → ¬K.secured b σ c T → ¬Disjoint T (A s b σ c)) ∧
  ∀ b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A s b σ c) →
    X.Sponsored D M w s b c T ∨ C.BasicClaim b T ∨ R.Due T b c ∨
      (X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
        if X.Near D i T then b = false ∨ ¬ X.Delegates D (L w) i T
        else X.grants i T b (X.sweepDraw v s)))

def SweepClaim (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : CoinSet F → JointDraw V → X.Orders)
    (A : CoinSet F → JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 v, 𝔼 w, X.ClaimCost P (Q v) (A v) w) + R.netFee ≤ p ∧
      (∀ v w, X.SweepStep K D L M v i w R (Q v w) (A v w)) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

include h

theorem local_mean (j : Fin (singleCount F)) (B : Draw (ContactIndex V) → ℚ) :
    (𝔼 v, 𝔼 s, B (X.localSwap j (v,s)).2) = 𝔼 s, B s := by
  have hh : (𝔼 z, B (X.localSwap j z).2) =
      𝔼 z : CoinSet F × Draw (ContactIndex V), B z.2 :=
    Fintype.expect_bijective _ (X.local_invol h j).bijective _ _ fun _ => rfl
  rw [← univ_product_univ,expect_product,expect_product] at hh
  simpa only [Fintype.expect_const] using hh

theorem local_cost (j : Fin (singleCount F)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy) :
    (𝔼 v, 𝔼 w, X.ClaimCost P Q (fun w s => A w (X.localSwap j (v,s)).2) w) =
      𝔼 w, X.ClaimCost P Q A w := by
  rw [expect_comm]
  refine expect_congr rfl fun w _ => ?_
  rw [ClaimCost,← X.local_mean h j (fun s => markBill (C := C) (A w s))]
  simp only [ClaimCost,expect_add_distrib,Fintype.expect_const]
  simp [Fintype.expect_eq_sum_div_card]

theorem sweep_outside (hj : j ∉ X.uSites) (hm : Stationary M)
    (H : X.NetClaim K P D L M j z) : X.SweepClaim K P D L M j z := by
  obtain ⟨R,Q,A,hp,hA,hR⟩ := H
  refine ⟨R,fun _ => Q,fun v w s => A w (X.localSwap j (v,s)).2,
    by rw [X.local_cost h P j];exact hp,?_,hR⟩
  intro v w
  constructor
  · intro b σ c s T hh
    exact (hA w).1 b σ c _ T (hm j w s _ b c T hh)
  intro b σ c s T e k I hd hn hh
  rcases (hA w).2 b σ c _ T e k I hd hn hh with ⟨l,hl,hw⟩|hb|hr|⟨hf,hg⟩
  · exact .inl ⟨l,hl,hm l w _ s b c T hw⟩
  · exact .inr (.inl hb)
  · exact .inr (.inr (.inl hr))
  refine .inr (.inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩))
  simp only [grants,splitRule,issued,X.sweepDraw_here h hj I]
  exact (hg ht).2

end
end Tuza.ColorPlan.RegularIndex
