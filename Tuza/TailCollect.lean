import Tuza.ReleaseBound

/-! # Simultaneous tails protection where the opposite site has a dispensable incidence -/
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


def TailClaim (i : Fin (singleCount F)) (z : ℝ) :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : JointDraw V → X.Orders)
    (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, X.ClaimCost P Q A w) + R.netFee ≤ z ∧
      (∀ w b σ c s T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A w s b σ c) →
        (b = false ∧ X.dispDuty T) ∨ C.BasicClaim b T ∨ R.Due T b c ∨
          (X.fulfills i T (Q w) b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
            if X.Near D i T then b = false ∨ ¬X.Delegates D (L w) i T else X.grants i T b s))) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

variable {z y : ℝ}

theorem tail_mark (A : X.MarkClaim K P D L i y) (hy : y ≤ z) :
    X.TailClaim K P D L i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := A
  exact ⟨R,Q,A,(add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans (hq.trans hy),
    fun w b σ c s T e k I hd hn hh => .inr (hA w b σ c s T e k I hd hn hh),hR⟩

include h hi

theorem collect_tail (hj : j ∈ X.outsiders D)
    (H : X.TailClaim K P D L i z) :
    X.NetClaim K P D L (X.dispContract j) i (z + X.dispCharge j i) := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ X.dispBuy j i b σ c
  refine ⟨R,Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.dispCharge j i := by
      have hu := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (A w s) (X.dispBuy j i)
      rw [expect_add_distrib,Fintype.expect_const] at hu
      have hv := (Rat.cast_le (K := ℝ)).mpr hu
      rw [Rat.cast_add] at hv
      unfold ClaimCost B
      linarith only [hv,X.disp_cost h hi j i]
    have ht := expect_le_expect (s := univ) fun w _ => hs w
    conv_rhs at ht => rw [expect_add_distrib,Fintype.expect_const]
    linarith only [ht,hq]
  intro w
  constructor
  · intro b σ c s T hm hn hh
    exact X.disp_protects K hm hn (hh.mono_right subset_union_right)
  intro b σ c s T e k I hd hn hh
  exact (hA w b σ c s T e k I hd hn (hh.mono_right subset_union_left)).imp_left
    (fun ht => ⟨j,hj,rfl,ht⟩)

end
end Tuza.ColorPlan.RegularIndex

