import Tuza.UnsharedFineShared

/-! # One reduced heads ticket for every giant demand -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace TicketSite
variable (R : C.TicketSite S)

theorem fine_conditional (hr : R.DuoRoles) (hf : R.fee = 5) : R.fineFee ≤ R.netFee - 29/32 := by
  have hh : ∃ j, (R.request j).role = .heads := by
    by_contra! hn
    have h' (j) : (R.request j).role = .light := (hr j).1.resolve_right (hn j)
    have hx : (R.contacts.card : ℚ) * (27/4) = 5 := by simpa [fee,h',TicketRole.rate] using hf
    by_cases h : R.contacts.card = 0
    · norm_num [h] at hx
    have hc : (1:ℚ) ≤ R.contacts.card := by exact_mod_cast (show 1 ≤ R.contacts.card by omega)
    linarith
  obtain ⟨j,hj⟩ := hh
  have hc : 1 ≤ R.headCount := by
    rw [headCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hp : 1 ≤ (univ.filter (fun j => (R.request j).role = .heads)).card :=
      card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact_mod_cast hp
  unfold fineFee
  linarith only [hc]

end TicketSite

namespace Giant
variable (A : C.Giant S f g m a r i) (J : C.SideBase S f p b d t)
    (ho : t ∉ extended G F) (K : C.BlockKit)
include A h J ho
variable (hp : p = g ∨ p = m ∧ t = r)
include hp

theorem fine_receipt
    (hl : ∀ e ∈ S, e ≠ f → ∀ T ∈ C.fullTriangles e, T = {g,a,r} ∨ T = {p,b,t}) :
    ∃ (R : C.TicketSite S) (Y : C.MarkBuy), R.DuoRoles ∧
      R.fee = 5 ∧
      markBill (C := C) Y + R.fee ≤ 79/2 ∧
      ∀ coin σ c T e k, C.Incidence S T e k → ¬ K.secured coin σ c T →
        Disjoint T (Y coin σ c) → R.Due T coin c ∨ ∃ l, C.Incidence S T f l := by
  obtain ⟨R,hr,hfee,hD⟩ := A.short_registration h J ho K hp
  obtain ⟨x,hx',hx,hq⟩ := A.short_common h J hp
  let E := fun c => act g a c ∨ act p b c
  let F : (V → Bool) → Edges V := fun c => if E c then {x} else ∅
  let Y : C.MarkBuy := fun coin _ => if coin then oneShort g a r p b else F
  have hm : (𝔼 c, ((F c).card : ℚ)) = mass E := by
    refine expect_congr rfl fun c _ => ?_
    by_cases hh : E c <;> simp [F,hh,Credits.bit]
  refine ⟨R,Y,hr,hfee,?_,?_⟩
  · simp only [markBill,Y,↓reduceIte,Bool.false_eq_true,Fintype.expect_const,hm,hfee]
    change mass E ≤ _ at hq
    linarith only [A.oneShort_mean p b,hq]
  intro coin σ c T e l I hn ha
  by_cases hef : e = f
  · exact .inr ⟨_,hef ▸ I⟩
  rcases hl e I.2.2.1 hef T I.full with rfl|rfl
  · have hA := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.second)
      (C.nonbase_blue A.ordinary.nonbase)
    cases coin
    · have hh : E c := .inl hA
      exact False.elim (disjoint_left.mp ha hx' (by simp [Y,F,hh]))
    exact False.elim ((A.oneShort_hits J ho c hA).1 ha)
  have hB := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single J.edge)
    (J.call.blue h.feasible)
  cases coin
  · have hh : E c := .inr hB
    exact False.elim (disjoint_left.mp ha hx (by simp [Y,F,hh]))
  exact .inl (hD σ c hn (fun hh => (A.oneShort_hits J ho c hh).2 hB ha))

end Giant
end
end Tuza.ColorPlan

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

def FineSweep (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : CoinSet F → JointDraw V → X.Orders)
    (A : CoinSet F → JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 v, 𝔼 w, X.ClaimCost P (Q v) (A v) w) + R.fineFee ≤ p ∧
      (∀ v w, X.SweepStep K D L M v i w R (Q v w) (A v w)) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem fine_of_sweep (H : X.SweepClaim K P D L M i z) :
    X.FineSweep K P D L M i z := by
  obtain ⟨R,Q,A,hp,hA,hR⟩ := H
  exact ⟨R,Q,A,(add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.fine_le)).trans hp,hA,hR⟩

include h hi

theorem fine_giant (hu : i ∈ X.uSites)
    (H : X.GiantLong i f) (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : (X.routedPrice P L' N i f + (195/2 : ℝ))/2 - 29/32 ≤ z) : X.FineSweep K P X.paidSitesAll (X.uSelected L' N) M i z := by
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
    suffices hw : (𝔼 v, 𝔼 w, X.ClaimCost P (Q' v) (A v) w) + ↑R.netFee ≤
        (↑(X.routedPrice P L' N i f) + (195/2 : ℝ))/2 by linarith only [hw,hz]
    rw [← Fintype.expect_const (ι := CoinSet F) (↑R.netFee : ℝ),←expect_add_distrib]
    refine le_trans (sweep_average (a := ↑(X.routedPrice P L' N i f)) (b := 195/2) i _ ?_ ?_) le_rfl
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

theorem fine_u_site (hu : i ∈ X.uSites)
    (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : 2939/32 ≤ z) : X.FineSweep K P X.paidSitesAll (X.uSelected L' N) M i z := by
  obtain ⟨_,f,H⟩ := mem_filter.mp hu
  apply X.fine_giant h hi K P M L' N hu H hm
  obtain ⟨hn,hk⟩ := X.referral_counts h hi P L' N hu H
  obtain ⟨_,_,_,_,_,_,_,_,_,A,_⟩ := H
  have hh : X.routedPrice P L' N i f ≤ 88 := (u_price_bounds (A.long_options h)).2.1 hn hk
  have ht := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at ht
  linarith only [ht,hz]

end
end Tuza.ColorPlan.RegularIndex
