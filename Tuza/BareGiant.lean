import Tuza.UnsharedFineTeam

/-! # Giant sites with order costs accounted for separately -/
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

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

/-- Orders remain available in each coverage step, but the cost here
only includes the purchases and ticket fees. -/
def BareSweep (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : CoinSet F → JointDraw V → X.Orders)
    (A : CoinSet F → JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 v, 𝔼 w, X.ClaimCost P (fun _ => X.noRequests) (A v) w) + R.fineFee ≤ p ∧
      (∀ v w, X.SweepStep K D L M v i w R (Q v w) (A v w)) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem sweep_bare_sub (H : X.BareSweep K P X.paidSitesAll (X.uSelected L' N) M i z) :
    X.BareSweep K P X.paidSitesAll (X.reserveSelected L' N) M i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro v w
  refine ⟨(hA v w).1,?_⟩
  intro b σ c s T e k I hd hn hh
  rcases (hA v w).2 b σ c s T e k I hd hn hh with hx|hx|hx|⟨hf,hg⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hx))
  refine .inr (.inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩))
  have hz := (hg ht).2
  by_cases hN : X.Near X.paidSitesAll i T
  · rw [ite_eq_left hN] at hz ⊢
    exact hz.imp_right fun hm hu => hm (X.d_sub L' N (X.reserve_sub L' N hu))
  rw [ite_eq_right hN] at hz ⊢
  exact hz

include h hi

theorem bare_discount (hu : i ∈ X.uSites) (H : X.GiantLong i f)
    {R : C.TicketSite (X.entry i)} {Y : C.MarkBuy} (hy : markBill (C := C) Y + R.fee ≤ 79/2) :
    let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
    (𝔼 w, X.ClaimCost P (fun _ => X.noRequests)
      (fun w s coin σ c => Y coin σ c ∪ X.routedOwn (X.uSelected L' N) Q i f w coin s c) w) + R.netFee ≤ 84 := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun coin σ c => Y coin σ c ∪ X.routedOwn (X.uSelected L' N) Q i f w coin s c
  have hb (w) : (𝔼 s, markBill (C := C) (B w s)) ≤ markBill (C := C) Y +
      Tuza.Requests.bill (X.routedOwn (X.uSelected L' N) Q i f w) := by
    have hh := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) Y (fun coin _ c => X.routedOwn (X.uSelected L' N) Q i f w coin s c)
    rwa [expect_add_distrib,Fintype.expect_const,mark_splits] at hh
  have hu' := expect_le_expect (s := univ) (fun w _ => hb w)
  rw [expect_add_distrib,Fintype.expect_const] at hu'
  have hc := X.sweep_credit h hi L' N hu H
  have hn := (X.referral_counts h hi P L' N hu H).1
  obtain ⟨_,_,_,_,_,_,_,_,_,E,_⟩ := H
  have hcost := X.routed_own_discount h (X.uSelected L' N) Q E.first
  have hu0 := (u_price_bounds (k := 0) (E.long_options h)).2.2 hn
  unfold uPrice at hu0
  rw [Nat.cast_zero,mul_zero,add_zero] at hu0
  have hz : (𝔼 w, 𝔼 s, markBill (C := C) (B w s)) + R.netFee ≤ 84 := by
    linarith only [hu',hy,R.net_le,hc,hcost,hu0]
  have hq := (Rat.cast_le (K := ℝ)).mpr hz
  push_cast at hq
  simp only [ClaimCost,X.no_orders,zero_add]
  simpa [Fintype.expect_eq_sum_div_card] using hq

theorem bare_giant (hu : i ∈ X.uSites)
    (H : X.GiantLong i f) (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : (84 + (195/2 : ℝ))/2 - 29/32 ≤ z) : X.BareSweep K P X.paidSitesAll (X.uSelected L' N) M i z := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  obtain ⟨g,m,r,a,j',p,b,d,t,E,J,ho,hp',hl⟩ := id H
  obtain ⟨R,Y,hr,hfee,hprice,hY⟩ := E.fine_receipt h J ho K hp' hl
  let Q' (v : CoinSet F) (_ : JointDraw V) := if (v i).val < 36 then Q else X.noRequests
  let A (v : CoinSet F) (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun coin σ c => Y coin σ c ∪
      if (v i).val < 36 then X.routedOwn (X.uSelected L' N) Q i f w coin s c else longCross f c
  refine ⟨R,Q',A,?_,?_,hr.safe⟩
  · have hcut : (R.fineFee : ℝ) ≤ (R.netFee : ℝ) - 29/32 := by
      have hh := (Rat.cast_le (K := ℝ)).mpr (R.fine_conditional hr hfee)
      push_cast at hh
      exact hh
    refine le_trans (add_le_add le_rfl hcut) ?_
    rw [← add_sub_assoc]
    suffices hw : (𝔼 v, 𝔼 w, X.ClaimCost P (fun _ => X.noRequests) (A v) w) + ↑R.netFee ≤
        (84 + (195/2 : ℝ))/2 by linarith only [hw,hz]
    rw [← Fintype.expect_const (ι := CoinSet F) (↑R.netFee : ℝ),←expect_add_distrib]
    refine le_trans (sweep_average (a := 84) (b := 195/2) i _ ?_ ?_) le_rfl
    · intro v hv
      simpa only [A,ite_eq_left hv] using X.bare_discount h hi P L' N hu H hprice
    intro v hv
    simpa only [A,ite_eq_right hv] using X.sweep_full_cost h P E.first hprice
  intro v w
  by_cases hv : (v i).val < 36
  · simp only [A,Q',ite_eq_left hv]
    exact X.routed_buy h hi K (X.uSelected L' N) M Q hu hv E J ho hm hY
  simp only [A,Q',ite_eq_right hv]
  exact X.sweep_full_buy K (X.uSelected L' N) M hm hY

theorem bare_u_site (hu : i ∈ X.uSites)
    (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : 2875/32 ≤ z) : X.BareSweep K P X.paidSitesAll (X.uSelected L' N) M i z := by
  obtain ⟨_,f,H⟩ := mem_filter.mp hu
  apply X.bare_giant h hi K P M L' N hu H hm
  linarith only [hz]

end
end Tuza.ColorPlan.RegularIndex
