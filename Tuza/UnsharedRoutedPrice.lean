import Tuza.UnsharedRoutedPermit
import Tuza.UnsharedGiant

/-! # A uniform price for giant sites using the reduced delegate rule -/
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

def routedPrice (i : Fin (singleCount F)) (f : Sym2 V) :=
  uPrice (X.splitsLong X.uBoundary i f).card (X.uBills L' N i f).card (C.exteriorBases f).card
    (X.enabledOrders P i f).card

include h hi
theorem routed_saving (hu : i ∈ X.uSites) (H : X.GiantLong i f) :
    let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
    X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (X.routedOwn (X.uSelected L' N) Q i f w)) : ℝ)
      ≤ X.routedPrice P L' N i f - 79/2 := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  have hc := X.sweep_credit h hi L' N hu H
  obtain ⟨_,_,_,_,_,_,_,_,_,A,_⟩ := H
  have hcost := X.routed_own_discount h (X.uSelected L' N) Q A.first
  have hm : (4 * (X.enabledOrders P i f).card : ℚ) +
      (𝔼 w, Tuza.Requests.bill (X.routedOwn (X.uSelected L' N) Q i f w)) ≤
      X.routedPrice P L' N i f - 79/2 := by
    unfold routedPrice uPrice
    linarith only [hc,hcost]
  have ht := (Rat.cast_le (K := ℝ)).mpr hm
  push_cast at ht
  exact (add_le_add (X.regular_price h hi P i f) le_rfl).trans ht

theorem routed_discount (hu : i ∈ X.uSites) (H : X.GiantLong i f)
    {R : C.TicketSite (X.entry i)} {Y : C.MarkBuy} (hy : markBill (C := C) Y + R.fee ≤ 79/2) :
    let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
    (𝔼 w, X.ClaimCost P (fun _ => Q)
      (fun w s coin σ c => Y coin σ c ∪ X.routedOwn (X.uSelected L' N) Q i f w coin s c) w) + R.netFee ≤ X.routedPrice P L' N i f := by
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
  have hz : (𝔼 w, 𝔼 s, markBill (C := C) (B w s)) + R.netFee ≤
      79/2 + (𝔼 w, Tuza.Requests.bill (X.routedOwn (X.uSelected L' N) Q i f w)) := by
    linarith only [hu',hy,R.net_le]
  have hq := (Rat.cast_le (K := ℝ)).mpr hz
  push_cast at hq
  have hs := X.routed_saving h hi P L' N hu H
  change X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (X.routedOwn (X.uSelected L' N) Q i f w)) : ℝ) ≤ X.routedPrice P L' N i f - 79/2 at hs
  have hz' : X.totalOrders P Q + (↑(𝔼 w, 𝔼 s, markBill (C := C) (B w s)) : ℝ) + R.netFee ≤
      X.routedPrice P L' N i f := by linarith only [hq,hs]
  simp only [ClaimCost,expect_add_distrib,Fintype.expect_const]
  simpa [Fintype.expect_eq_sum_div_card] using hz'

theorem routed_giant (hu : i ∈ X.uSites)
    (H : X.GiantLong i f) (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : (X.routedPrice P L' N i f + (195/2 : ℝ))/2 ≤ z) : X.SweepClaim K P X.paidSitesAll (X.uSelected L' N) M i z := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  obtain ⟨g,m,r,a,j',p,b,d,t,E,J,ho,hp',hl⟩ := id H
  obtain ⟨R,Y,hr,hprice,hY⟩ := E.short_receipt h J ho K hp' hl
  let Q' (v : CoinSet F) (_ : JointDraw V) := if (v i).val < 36 then Q else X.noRequests
  let A (v : CoinSet F) (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun coin σ c => Y coin σ c ∪
      if (v i).val < 36 then X.routedOwn (X.uSelected L' N) Q i f w coin s c else longCross f c
  refine ⟨R,Q',A,?_,?_,hr.safe⟩
  · rw [← Fintype.expect_const (ι := CoinSet F) (↑R.netFee : ℝ),←expect_add_distrib]
    refine le_trans (sweep_average (a := ↑(X.routedPrice P L' N i f)) (b := 195/2) i _ ?_ ?_) (by linarith only [hz])
    · intro v hv
      simpa only [A,Q',ite_eq_left hv] using X.routed_discount h hi P L' N hu H hprice
    intro v hv
    simpa only [A,Q',ite_eq_right hv] using X.sweep_full_cost h P E.first hprice
  intro v w
  by_cases hv : (v i).val < 36
  · simp only [A,Q',ite_eq_left hv]
    exact X.routed_buy h hi K (X.uSelected L' N) M Q hu hv E J ho hm hY
  simp only [A,Q',ite_eq_right hv]
  exact X.sweep_full_buy K (X.uSelected L' N) M hm hY

theorem sweep_routed (hu : i ∈ X.uSites)
    (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : 95 ≤ z) : X.SweepClaim K P X.paidSitesAll (X.uSelected L' N) M i z := by
  obtain ⟨_,f,H⟩ := mem_filter.mp hu
  apply X.routed_giant h hi K P M L' N hu H hm
  obtain ⟨hn,hk⟩ := X.sweep_counts h hi P L' N hu H
  obtain ⟨_,_,_,_,_,_,_,_,_,A,_⟩ := H
  have hh : X.routedPrice P L' N i f ≤ 185/2 := (u_price_bounds (A.long_options h)).1 hn hk
  have ht := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at ht
  linarith only [ht,hz]

end
end Tuza.ColorPlan.RegularIndex
