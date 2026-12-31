import Tuza.UnsharedDiscount
import Tuza.UnsharedTotal

/-! # An entire family of giant sites with synchronized external permissions -/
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

open Credits (bit)

omit [DecidableEq V] [Fintype V] in
theorem sweep_average (i : Fin (singleCount F)) (p : CoinSet F → ℝ)
    {a b : ℝ} (hg : ∀ v, (v i).val < 36 → p v ≤ a)
    (hb : ∀ v, ¬(v i).val < 36 → p v ≤ b) :
    (𝔼 v, p v) ≤ (a+b)/2 := by
  have hh : (𝔼 v : CoinSet F, (↑(bit ((v i).val < 36)) : ℝ)) = 1/2 := by
    have hx : (𝔼 v : CoinSet F, bit ((v i).val < 36)) = 1/2 := by
      rw [draw_mean i (fun t => bit (t.val < 36)),below (by decide)]
      norm_num
    simpa [Fintype.expect_eq_sum_div_card] using congrArg (Rat.cast (K := ℝ)) hx
  have hu : (𝔼 v, p v) ≤ 𝔼 v : CoinSet F, ((↑(bit ((v i).val < 36)) : ℝ) * (a-b) + b) := by
    refine expect_le_expect fun v _ => ?_
    by_cases hv : (v i).val < 36
    · rw [Credits.bit_yes hv,Rat.cast_one,one_mul,sub_add_cancel]
      exact hg v hv
    rw [Credits.bit_no hv,Rat.cast_zero,zero_mul,zero_add]
    exact hb v hv
  rw [expect_add_distrib,Fintype.expect_const,←expect_mul,hh] at hu
  linarith only [hu]

include h
theorem sweep_full_cost (hf : f ∈ X.entry i)
    {R : C.TicketSite (X.entry i)} {Y : C.MarkBuy} (hy : markBill (C := C) Y + R.fee ≤ 79/2) :
    (𝔼 w, X.ClaimCost P (fun _ => X.noRequests)
      (fun _ _ coin σ c => Y coin σ c ∪ longCross f c) w) + R.netFee ≤ 195/2 := by
  have hb := MarkBuy.union_bound (C := C) Y (fun _ _ => longCross f)
  rw [longCross_bill C (h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) hf))] at hb
  have hh : markBill (C := C) (fun coin σ c => Y coin σ c ∪ longCross f c) +
      R.netFee ≤ 195/2 := by linarith only [hb,hy,R.net_le]
  have hm := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hm
  simpa only [ClaimCost,Fintype.expect_const,X.no_orders,zero_add] using hm

omit h in
theorem sweep_full_buy (hm : ∀ w s b c T, ¬ M i w s b c T)
    {R : C.TicketSite (X.entry i)} {Y : C.MarkBuy}
    (hY : ∀ coin σ c T e k, C.Incidence (X.entry i) T e k → ¬ K.secured coin σ c T →
      Disjoint T (Y coin σ c) → R.Due T coin c ∨ ∃ l, C.Incidence (X.entry i) T f l) :
    X.SweepStep K X.paidSitesAll L M v i w R X.noRequests
      (fun _ coin σ c => Y coin σ c ∪ longCross f c) := by
  refine ⟨fun coin _ c s T hh => False.elim (hm w s coin c T hh),?_⟩
  intro coin σ c s T e k I hd hn ha
  rcases hY coin σ c T e k I hn (ha.mono_right subset_union_left) with hh|⟨l,H⟩
  · exact .inr (.inr (.inl hh))
  have hx : crossing f c := (H.unpaid hn).1
  exact False.elim (disjoint_left.mp ha H.demand_mem (mem_union_right _ (by simp [longCross,hx])))

include hi
theorem sweep_giant (hu : i ∈ X.uSites)
    (hp : X.ProtectedEnds X.paidSitesAll M i) (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : 371/4 ≤ z) : X.SweepClaim K P X.paidSitesAll L M i z := by
  obtain ⟨_,f,H⟩ := mem_filter.mp hu
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  obtain ⟨g,m,r,a,j',p,b,d,t,E,J,ho,hp',hl⟩ := id H
  obtain ⟨R,Y,hr,hprice,hY⟩ := E.short_receipt h J ho K hp' hl
  let Q' (v : CoinSet F) (_ : JointDraw V) := if (v i).val < 36 then Q else X.noRequests
  let A (v : CoinSet F) (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun coin σ c => Y coin σ c ∪
      if (v i).val < 36 then X.uOwn Q i f w coin s c else longCross f c
  refine ⟨R,Q',A,?_,?_,hr.safe⟩
  · rw [← Fintype.expect_const (ι := CoinSet F) (↑R.netFee : ℝ),←expect_add_distrib]
    refine le_trans (sweep_average (a := 88) (b := 195/2) i _ ?_ ?_) (by linarith only [hz])
    · intro v hv
      simpa only [A,Q',ite_eq_left hv] using X.sweep_discount h hi P H hprice
    intro v hv
    simpa only [A,Q',ite_eq_right hv] using X.sweep_full_cost h P E.first hprice
  intro v w
  by_cases hv : (v i).val < 36
  · simp only [A,Q',ite_eq_left hv]
    exact X.sweep_buy h hi K L M Q hu hv E J ho hp hm hY
  simp only [A,Q',ite_eq_right hv]
  exact X.sweep_full_buy K L M hm hY

theorem sweep_joint (q : Fin (singleCount F) → ℝ) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, X.ProtectedEnds X.paidSitesAll M i ∧
      (∀ w s b c T, ¬M i w s b c T) ∧ 371/4 ≤ q i)
    (ho : ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
      X.NetClaim K P X.paidSitesAll L M i (q i)) :
    X.SweepJoint P K X.paidSitesAll L (∑ i ∈ X.outsiders X.paidSitesAll, q i) := by
  apply X.contracts_sweep P K _ L M
  intro i hi'
  by_cases hU : i ∈ X.uSites
  · obtain ⟨hp,hm,hq⟩ := hu i hU
    exact X.sweep_giant h hi K P L M hU hp hm hq
  exact X.sweep_outside h K P _ L M hU hs (ho i hi' hU)

end
end Tuza.ColorPlan.RegularIndex
