import Tuza.UnsharedConsent

/-! # On the favorable coin outcome a giant can pay for all remaining tests and orders -/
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

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

include h

theorem u_own_discount (hf : f ∈ X.entry i) :
    (𝔼 w, Tuza.Requests.bill (X.uOwn Q i f w)) ≤ 58 - 36 * X.savingLong X.uBoundary uSilent Q i f true := by
  have he := h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) hf)
  have hp (w s) : (𝔼 c, ((X.uOwn Q i f w true s c).card : ℚ)) ≤
      1/2 - halfPow (X.refusals X.uBoundary uSilent Q i f w true s).card / 2 := by
    have hm := longTake_bound h.feasible he (X.refusal_tests X.uBoundary uSilent Q i f w true s)
    rw [Credits.halfPow_succ] at hm
    refine le_trans ?_ hm
    refine expect_le_expect fun c _ => ?_
    by_cases H : longTake f (X.refusals X.uBoundary uSilent Q i f w true s) c <;>
      simp [uOwn,keptLong,H]
  let Z (w b) := 𝔼 s, 𝔼 c, ((X.uOwn Q i f w b s c).card : ℚ)
  have hb (w) : Tuza.Requests.bill (X.uOwn Q i f w) =
      72 * Z w true + 44 * Z w false := branches (Z w)
  have ht (w) : Z w false = 1/2 := by
    have hc : (𝔼 c, ((longCross f c).card : ℚ)) = 1/2 := by
      rw [← Cut.edge_half he false]
      apply expect_congr rfl
      intro c _
      cases hh : Cut.same c f <;> simp [longCross,crossing,hh]
    simp only [Z,uOwn,Bool.false_eq_true,↓reduceIte,hc,Fintype.expect_const]
  have hq : (𝔼 w, Z w true) ≤ 1/2 - X.savingLong X.uBoundary uSilent Q i f true / 2 := by
    rw [savingLong,expect_div,← Fintype.expect_const (ι := JointDraw V) (1/2 : ℚ),
      ← expect_sub_distrib]
    refine expect_le_expect fun w _ => ?_
    rw [expect_div,← Fintype.expect_const (ι := Draw (ContactIndex V)) (1/2 : ℚ),
      ← expect_sub_distrib]
    exact expect_le_expect fun s _ => hp w s
  simp only [hb,ht,expect_add_distrib,←mul_expect,Fintype.expect_const]
  linarith only [hq]

omit h in
private theorem sweep_number {n k e : ℕ}
    (hn : n ≤ 3) (hk : n+k ≤ 4) (he : e ≤ 1)
    (hx : 0 < e → n ≤ 1 ∧ n + k ≤ 2) :
    (19/2 : ℚ) + 4*k ≤ 36 * (halfPow e * (3/4)^n) := by
  have ht : ∀ n : Fin 4, ∀ k : Fin 5, ∀ e : Fin 2, n.val+k.val ≤ 4 →
      (0 < e.val → n.val ≤ 1 ∧ n.val + k.val ≤ 2) →
      (19/2 : ℚ) + 4*k.val ≤ 36 * (halfPow e.val * (3/4)^n.val) := by decide +kernel
  exact ht ⟨n,by omega⟩ ⟨k,by omega⟩ ⟨e,by omega⟩ hk hx

include hi
theorem sweep_saving (H : X.GiantLong i f) :
    let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
    X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (X.uOwn Q i f w)) : ℝ) ≤ 97/2 := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  obtain ⟨g,m,r,a,j',p,b,d,t,A,J,ho,_⟩ := H
  have hu := X.u_internal h i f r t
  obtain ⟨hn,hk,hx⟩ := X.enabled_split h hi P X.uBoundary A J ho hu.1
  have hh := X.savings_bound h X.uBoundary uSilent Q i f true
  have hr := X.retained_floor X.uBoundary uSilent Q
    (fun w => card_le_card (X.fixed_at_head h _ _ A.first hu w))
  have hs := (mul_le_mul_of_nonneg_right hr (by positivity)).trans hh
  have hc := (sweep_number hn hk (A.long_options h) (fun he => hx (card_pos.mp he))).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hcost := X.u_own_discount h Q A.first
  have hm : (4 * (X.enabledOrders P i f).card : ℚ) +
      (𝔼 w, Tuza.Requests.bill (X.uOwn Q i f w)) ≤ 97/2 := by linarith only [hc,hcost]
  have ht := (Rat.cast_le (K := ℝ)).mpr hm
  push_cast at ht
  exact (add_le_add (X.regular_price h hi P i f) le_rfl).trans ht

theorem sweep_discount (H : X.GiantLong i f)
    {R : C.TicketSite (X.entry i)} {Y : C.MarkBuy} (hy : markBill (C := C) Y + R.fee ≤ 79/2) :
    let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
    (𝔼 w, X.ClaimCost P (fun _ => Q)
      (fun w s coin σ c => Y coin σ c ∪ X.uOwn Q i f w coin s c) w) + R.netFee ≤ 88 := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun coin σ c => Y coin σ c ∪ X.uOwn Q i f w coin s c
  have hb (w) : (𝔼 s, markBill (C := C) (B w s)) ≤ markBill (C := C) Y +
      Tuza.Requests.bill (X.uOwn Q i f w) := by
    have hh := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) Y (fun coin _ c => X.uOwn Q i f w coin s c)
    rwa [expect_add_distrib,Fintype.expect_const,mark_splits] at hh
  have hu := expect_le_expect (s := univ) (fun w _ => hb w)
  rw [expect_add_distrib,Fintype.expect_const] at hu
  have hz : (𝔼 w, 𝔼 s, markBill (C := C) (B w s)) + R.netFee ≤
      79/2 + (𝔼 w, Tuza.Requests.bill (X.uOwn Q i f w)) := by
    linarith only [hu,hy,R.net_le]
  have hq := (Rat.cast_le (K := ℝ)).mpr hz
  push_cast at hq
  have hs := X.sweep_saving h hi P H
  change X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (X.uOwn Q i f w)) : ℝ) ≤ 97/2 at hs
  have hz' : X.totalOrders P Q + (↑(𝔼 w, 𝔼 s, markBill (C := C) (B w s)) : ℝ) + R.netFee ≤
      88 := by linarith only [hq,hs]
  simp only [ClaimCost,expect_add_distrib,Fintype.expect_const]
  simpa [Fintype.expect_eq_sum_div_card] using hz'

end
end Tuza.ColorPlan.RegularIndex
