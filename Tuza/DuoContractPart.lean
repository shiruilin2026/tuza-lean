import Tuza.DuoImproved
import Tuza.ContractFee

/-! # Contract payments on the remaining head requests of a short pair -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}

/-- Keep the purchases promised on these contacts. Unpaid incidences must have
a sponsor in the same outcome, or an ordinary permission. -/
def ContractPart (i : Fin (singleCount F)) (U : Bool → Edges V → Prop) (p : ℝ) :=
  ∃ (Q : X.Orders) (Y : JointDraw V → SplitPurchase V),
    X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (Y w)) : ℝ) ≤ p ∧
    (∀ w b σ c s T, U b T → M i w s b c T → ¬K.secured b σ c T →
      ¬Disjoint T (Y w b s c)) ∧
    ∀ w b σ c s T e k, C.Incidence (X.entry i) T e k →
      ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (Y w b s c) →
      U b T → X.Sponsored D M w s b c T ∨
      (X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
        if X.Near D i T then b = false ∨ ¬X.Delegates D (L w) i T else X.grants i T b s))

theorem ordinary_part (A : X.PartialBill K P D L i U p')
    (hn : ∀ w s b c T, U b T → ¬M i w s b c T) : X.ContractPart K P D L M i U p' := by
  obtain ⟨Q,Y,hq,hY⟩ := A
  exact ⟨Q,Y,hq,fun w b _ c s T hU hM => False.elim (hn w s b c T hU hM),
    fun w b σ c s T e k I hd hu hh hU => .inr (hY w b σ c s T e k I hd hu hh hU)⟩

theorem merge_parts (A : X.ContractPart K P D L M i U p')
    (B : X.ContractPart K P D L M i W' q') :
    X.ContractPart K P D L M i (fun b T => U b T ∨ W' b T) (p' + q') := by
  obtain ⟨Q,Y,hY,hy,cY⟩ := A
  obtain ⟨R,Z,hZ,hz,cZ⟩ := B
  let V' : Bool → X.Orders := fun b => if b then Q else R
  refine ⟨X.combineOrders V',fun w b s c => Y w b s c ∪ Z w b s c,?_,?_,?_⟩
  · have hh := expect_le_expect (s := univ) fun w _ => bill_union (Y w) (Z w)
    rw [expect_add_distrib] at hh
    have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
    rw [Rat.cast_add] at hh'
    unfold V'
    linarith only [hh',hY,hZ,X.paired_price P Q R]
  · intro w b σ c s T hT hm hu hh
    rcases hT with hT|hT
    · exact hy w b σ c s T hT hm hu (hh.mono_right subset_union_left)
    exact hz w b σ c s T hT hm hu (hh.mono_right subset_union_right)
  intro w b σ c s T e k I hd hu hh hT
  rcases hT with hT|hT
  · refine (cY w b σ c s T e k I hd hu (hh.mono_right subset_union_left) hT).imp_right ?_
    exact fun hr => ⟨X.fulfill_lift (B := V') true hr.1,hr.2⟩
  refine (cZ w b σ c s T e k I hd hu (hh.mono_right subset_union_right) hT).imp_right ?_
  exact fun hr => ⟨X.fulfill_lift (B := V') false hr.1,hr.2⟩

theorem duo_contract {p : ℚ} (H : K.DuoPlan (X.entry i) U p)
    (A : X.ContractPart K P D L M i U p') (hp : p' ≤ p)
    (hm : ∀ w s b c T, M i w s b c T → U b T) :
    X.ContractClaim K P D L M i 86 := by
  obtain ⟨R,B,hR,_,hq,hc⟩ := H
  obtain ⟨Q,Y,hY,hy,cY⟩ := A
  refine ⟨R,fun _ => Q,fun w s b σ c => B b σ c ∪ Y w b s c,?_,?_,hR.safe⟩
  · have hb (w) :
        (𝔼 s,markBill (C := C) (fun b σ c => B b σ c ∪ Y w b s c)) ≤
        markBill (C := C) B + Tuza.Requests.bill (Y w) := by
      have h' := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) B (fun b _ c => Y w b s c)
      rw [expect_add_distrib,Fintype.expect_const,mark_split (C := C)] at h'
      exact h'
    have hh := expect_le_expect (s := univ) fun w _ => hb w
    rw [expect_add_distrib,Fintype.expect_const] at hh
    have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
    have hq' := (Rat.cast_le (K:=ℝ)).mpr hq
    push_cast at hh' hq'
    unfold ClaimCost
    rw [expect_add_distrib,Fintype.expect_const]
    have hc' := show X.totalOrders P Q +
        (↑(𝔼 w, 𝔼 s, markBill (C := C) (fun b σ c => B b σ c ∪ Y w b s c)) : ℝ) +
        (↑R.fee : ℝ) ≤ 86 by linarith only [hh',hY,hq',hp]
    simpa [Fintype.expect_eq_sum_div_card] using hc'
  intro w
  constructor
  · intro b σ c s T hT hu hh
    exact hy w b σ c s T (hm w s b c T hT) hT hu (hh.mono_right subset_union_right)
  intro b σ c s T e k I hd hu hh
  rcases hc b σ c T e k I hd hu (hh.mono_right subset_union_left) with hr|hU
  · exact .inr (.inr (.inl hr))
  exact (cY w b σ c s T e k I hd hu (hh.mono_right subset_union_right) hU).imp_right
    (fun h => .inr (.inr h))

end RegularIndex
end
end Tuza.ColorPlan
