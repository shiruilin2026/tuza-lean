import Tuza.UnsharedRelease

/-! # Synchronized purchases when the released bases are bought once -/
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

def SweepBundle (E : Edges V) (i : Fin (singleCount F)) (z : ℝ) : Prop :=
  ∃ (Q : CoinSet F → X.Orders) (B : CoinSet F → JointDraw V → SplitPurchase V),
    (𝔼 v, (X.totalOrders P (Q v) + (↑(𝔼 w, Tuza.Requests.bill (B v w)) : ℝ))) ≤ z ∧
      ∀ v w b σ c s T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (B v w b s c) →
        (∃ a ∈ E, a ∈ T) ∨
          (X.fulfills i T (Q v) b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
            if X.Near X.paidSitesAll i T then b = false ∨ ¬X.Delegates X.paidSitesAll (L w) i T
            else X.grants i T b (X.sweepDraw v s)))

include h hi
theorem released_bundle (hu : i ∈ X.uSites) (hz : 329/4 ≤ z) :
    X.SweepBundle K P (X.uSelected L' N) (releasedEdges C) i z := by
  obtain ⟨_,f,H⟩ := mem_filter.mp hu
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  let L := X.uSelected L' N
  obtain ⟨Y,hq,hY⟩ := X.u_release_short h K H
  obtain ⟨g,m,r,a,j',p,b,d,t,A,J,ho,_⟩ := id H
  let Z := Tuza.Requests.long (ContactIndex V) f
  let Q' (v : CoinSet F) := if (v i).val < 36 then Q else X.noRequests
  let B (v : CoinSet F) (w : JointDraw V) : SplitPurchase V :=
    fun coin s c => Y coin s c ∪
      if (v i).val < 36 then X.routedOwn L Q i f w coin s c else Z coin s c
  refine ⟨Q',B,?_,?_⟩
  · refine le_trans (sweep_average (a := 155/2) (b := 87) i _ ?_ ?_) (by linarith only [hz])
    · intro v hv
      have hh := expect_le_expect (s := univ) fun w _ => bill_union Y (X.routedOwn L Q i f w)
      rw [expect_add_distrib,Fintype.expect_const,hq] at hh
      have hh' := (Rat.cast_le (K := ℝ)).mpr hh
      push_cast at hh'
      obtain ⟨hn,hk⟩ := X.referral_counts h hi P L' N hu H
      have ht : X.routedPrice P L' N i f ≤ 88 := (u_price_bounds (A.long_options h)).2.1 hn hk
      have ht' := (Rat.cast_le (K := ℝ)).mpr ht
      push_cast at ht'
      have hs := X.routed_saving h hi P L' N hu H
      change X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (X.routedOwn L Q i f w)) : ℝ)
        ≤ X.routedPrice P L' N i f - 79/2 at hs
      simp only [Q',B,ite_eq_left hv]
      linarith only [hh',ht',hs]
    intro v hv
    have hx : Tuza.Requests.bill Z = 58 :=
      long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
    have hh := (Rat.cast_le (K := ℝ)).mpr ((bill_union Y Z).trans (add_le_add hq.le hx.le))
    push_cast at hh
    simp only [Q',B,ite_eq_right hv,X.no_orders,Fintype.expect_const]
    linarith only [hh]
  intro v w coin σ c s T e k I hd hn ha
  rcases hY coin σ c s T e k I hn (ha.mono_right subset_union_left) with hh|⟨l,H⟩
  · exact .inl hh
  by_cases hv : (v i).val < 36
  case neg =>
    simp only [B,ite_eq_right hv] at ha
    exact False.elim (disjoint_left.mp ha H.demand_mem (mem_union_right _ (mem_buy (H.unpaid hn).1)))
  simp only [B,Q',ite_eq_left hv] at ha ⊢
  obtain ⟨rfl,hx⟩ := X.routed_own_permit h K L Q H hd hn (ha.mono_right subset_union_right)
  have hs := A.single_partner h hx.1
  refine .inr ⟨hx.2.1,?_⟩
  intro ht
  refine ⟨(X.adjacent_iff h I hs ht).mpr ?_,?_⟩
  · have hc : X.AllowedHeads i (C.basicTriangles f) := by
      refine X.basic_guarded h rfl A.first ?_
      intro U e k W hk hd
      exact A.guard_addition h hi W hk hd J.edge J.other (J.exterior ho)
    intro hd'
    simpa [Near] using hc T hx.1 I hd hd'
  by_cases hN : X.Near X.paidSitesAll i T
  · rw [ite_eq_left hN]
    obtain ⟨j,hj,hj',hh⟩ := hN
    have hn' : X.Near X.uBoundary i T := ⟨j,hj,X.u_near hj',hh⟩
    have hl := hx.2.2 ht
    rwa [ite_eq_left hn',X.route_iff] at hl
  rw [ite_eq_right hN]
  exact X.routed_long h L Q hu hv A hd hx ht hN

end
end Tuza.ColorPlan.RegularIndex
