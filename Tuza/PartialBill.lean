import Tuza.MarkPageBill

/-! # Adding protected demands to a marked purchase and a ticket site -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)

open Credits (bit)
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {p q : ℝ} {U' W' : Bool → Edges V → Prop}

def PartialBill (i : Fin (singleCount F)) (U : Bool → Edges V → Prop) (p : ℝ) : Prop :=
  ∃ (Q : X.Orders) (A : JointDraw V → SplitPurchase V),
    X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (A w)) : ℝ) ≤ p ∧
    ∀ w b σ c s T e k, C.Incidence (X.entry i) T e k →
    ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A w b s c) →
    U b T → X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
      if X.Near D i T then b = false ∨ ¬ X.Delegates D (L w) i T else X.grants i T b s)

abbrev HeadBill (i : Fin (singleCount F)) (T : Edges V) (p : ℝ) :=
  X.PartialBill K P D L i (fun b U => b = true ∧ U = T) p

theorem empty_bill (i : Fin (singleCount F)) :
    X.PartialBill K P D L i (fun _ _ => False) 0 := by
  refine ⟨X.noRequests, fun _ _ _ _ => ∅, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ hh => hh.elim⟩
  simp [X.no_orders P,Tuza.Requests.bill,Tuza.Requests.price]

theorem join_bill (A : X.PartialBill K P D L i U' p) (B : X.PartialBill K P D L i W' q) :
    X.PartialBill K P D L i (fun b T => U' b T ∨ W' b T) (p + q) := by
  obtain ⟨Q,A,hA,cA⟩ := A
  obtain ⟨R,B,hB,cB⟩ := B
  let M : Bool → X.Orders := fun b => if b then Q else R
  refine ⟨X.combineOrders M,fun w b s c => A w b s c ∪ B w b s c,?_,?_⟩
  · have hh := expect_le_expect (s := univ) fun w _ => bill_union (A w) (B w)
    rw [expect_add_distrib] at hh
    have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
    rw [Rat.cast_add] at hh'
    unfold M
    linarith only [hh', hA,hB,X.paired_price P Q R]
  intro w b σ c s T e k I hd hu ha hv
  rcases hv with hU|hW
  · obtain ⟨hf,hp⟩ := cA w b σ c s T e k I hd hu (ha.mono_right subset_union_left) hU
    exact ⟨X.fulfill_lift (B := M) true hf,hp⟩
  obtain ⟨hf,hp⟩ := cB w b σ c s T e k I hd hu (ha.mono_right subset_union_right) hW
  exact ⟨X.fulfill_lift (B := M) false hf,hp⟩

theorem mark_split (B : SplitPurchase V) :
    (𝔼 s, markBill (C := C) (fun b _ c => B b s c)) = Tuza.Requests.bill B := by
  simp only [markBill, Fintype.expect_const, expect_add_distrib, ← mul_expect]
  exact (branches (fun b => 𝔼 s, 𝔼 c, ((B b s c).card : ℚ))).symm

theorem finish_bill (R : C.TicketSite (X.entry i))
    (hr : ∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)
    (A : C.MarkBuy) (H : X.PartialBill K P D L i U' p)
    (hc : ∀ b σ c T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A b σ c) →
        R.Due T b c ∨ U' b T)
    (hp : (markBill (C := C) A : ℝ) + R.fee + p ≤ q) :
    X.MarkPageBill K P D L i q := by
  obtain ⟨Q,B,hB,cB⟩ := H
  refine ⟨R,fun _ => Q,fun w s b σ c => A b σ c ∪ B w b s c,?_,?_,hr⟩
  · have hb (w) :
        (𝔼 s,markBill (C := C) (fun b σ c => A b σ c ∪ B w b s c)) ≤
        markBill (C := C) A + Tuza.Requests.bill (B w) := by
      have h' := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) A (fun b _ c => B w b s c)
      rw [expect_add_distrib,Fintype.expect_const,mark_split (C := C)] at h'
      exact h'
    have hh := expect_le_expect (s := univ) fun w _ => hb w
    rw [expect_add_distrib,Fintype.expect_const] at hh
    have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
    rw [Rat.cast_add] at hh'
    rw [expect_add_distrib,Fintype.expect_const]
    have hc' := show X.totalOrders P Q +
        (↑(𝔼 w, 𝔼 s, markBill (C := C) (fun b σ c => A b σ c ∪ B w b s c)) : ℝ) +
        (↑R.fee : ℝ) ≤ q by linarith only [hh',hB,hp]
    simpa [Fintype.expect_eq_sum_div_card] using hc'
  intro w b σ c s T e k I hd hu ha
  exact (hc b σ c T e k I hd hu (ha.mono_right subset_union_left)).imp_right
    (cB w b σ c s T e k I hd hu (ha.mono_right subset_union_right))

end
end Tuza.ColorPlan.RegularIndex
