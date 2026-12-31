import Tuza.UnsharedRouted

/-! # Honoring every delegate across a synchronized draw -/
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

def routedOwn (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V) :
    SplitPurchase V :=
  fun coin s c => if coin then X.keptLong X.uBoundary (X.sweepRouted L) Q i f w true s c
    else longCross f c

include h

theorem routed_own_permit {w : JointDraw V} {s : Draw (ContactIndex V)} {c : V → Bool}
    {σ : C.B → Fin 3} {coin : Bool}
    (H : C.Incidence (X.entry i) T f k)
    (hd : ¬C.Dispensable (X.entry i) T) (hn : ¬K.secured coin σ c T)
    (ha : Disjoint T (X.routedOwn L Q i f w coin s c)) :
    coin = true ∧ X.longPermit X.uBoundary (X.sweepRouted L) Q i f w true s T := by
  have hec := (H.unpaid hn).1
  cases coin
  · have hf : f ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := H; simp
    exact False.elim (disjoint_left.mp ha hf (by simp [routedOwn,longCross,crossing,hec]))
  refine ⟨rfl,?_⟩
  by_contra hv
  obtain ⟨ht,_,_,_,p,hp',r,hr,_,rfl⟩ := H
  have hfc : Cut.same c p = false :=
    Bool.eq_false_iff.mpr (fun hh => hn ⟨p,by simp,.inl ⟨hp',hh⟩⟩)
  have hrc := Trial.red_same ht hec hfc
  have hm := red_unpaid h.feasible hr hrc (K := K) (b := true) (σ := σ)
    (fun hh => hn ⟨r,by simp,.inr hh⟩)
  have ht' : longTake f (X.refusals X.uBoundary (X.sweepRouted L) Q i f w true s) c :=
    ⟨p,mem_filter.mpr ⟨hp',r,hr,hm,ht,hd,hv⟩,hec,hfc⟩
  exact disjoint_left.mp ha (by simp : f ∈ _) (by simp [routedOwn,keptLong,ht'])

theorem routed_own_discount (hf : f ∈ X.entry i) :
    (𝔼 w, Tuza.Requests.bill (X.routedOwn L Q i f w)) ≤ 58 - 36 * X.savingLong X.uBoundary (X.sweepRouted L) Q i f true := by
  have he := h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) hf)
  have hp (w s) : (𝔼 c, ((X.routedOwn L Q i f w true s c).card : ℚ)) ≤
      1/2 - halfPow (X.refusals X.uBoundary (X.sweepRouted L) Q i f w true s).card / 2 := by
    have hm := longTake_bound h.feasible he (X.refusal_tests X.uBoundary (X.sweepRouted L) Q i f w true s)
    rw [Credits.halfPow_succ] at hm
    refine le_trans ?_ hm
    refine expect_le_expect fun c _ => ?_
    by_cases H : longTake f (X.refusals X.uBoundary (X.sweepRouted L) Q i f w true s) c <;>
      simp [routedOwn,keptLong,H]
  let Z (w b) := 𝔼 s, 𝔼 c, ((X.routedOwn L Q i f w b s c).card : ℚ)
  have hb (w) : Tuza.Requests.bill (X.routedOwn L Q i f w) =
      72 * Z w true + 44 * Z w false := branches (Z w)
  have ht (w) : Z w false = 1/2 := by
    have hc : (𝔼 c, ((longCross f c).card : ℚ)) = 1/2 := by
      rw [← Cut.edge_half he false]
      apply expect_congr rfl
      intro c _
      cases hh : Cut.same c f <;> simp [longCross,crossing,hh]
    simp only [Z,routedOwn,Bool.false_eq_true,↓reduceIte,hc,Fintype.expect_const]
  have hq : (𝔼 w, Z w true) ≤ 1/2 - X.savingLong X.uBoundary (X.sweepRouted L) Q i f true / 2 := by
    rw [savingLong,expect_div,← Fintype.expect_const (ι := JointDraw V) (1/2 : ℚ),
      ← expect_sub_distrib]
    refine expect_le_expect fun w _ => ?_
    rw [expect_div,← Fintype.expect_const (ι := Draw (ContactIndex V)) (1/2 : ℚ),
      ← expect_sub_distrib]
    exact expect_le_expect fun s _ => hp w s
  simp only [hb,ht,expect_add_distrib,←mul_expect,Fintype.expect_const]
  linarith only [hq]

theorem routed_long (hu : i ∈ X.uSites) (hv : (v i).val < 36)
    (A : C.Giant (X.entry i) f g m a r j') (hd : ¬ C.Dispensable (X.entry i) T)
    (H : X.longPermit X.uBoundary (X.sweepRouted L) Q i f w true s T)
    (ht : ¬ X.ToRegular i T) (hp : ¬ X.Near X.paidSitesAll i T) :
    X.grants i T true (X.sweepDraw v s) := by
  by_cases hm : X.Near X.uBoundary i T
  case neg =>
    have hh := H.2.2 ht
    rw [ite_eq_right hm] at hh
    simp only [grants,splitRule,issued,X.sweep_untied hu hm]
    exact hh
  obtain ⟨j,hj,hj',l,k,Y,he⟩ := X.split_opponent h X.paidSitesAll A
    (mem_filter.mpr ⟨H.1,ht,hp,hd⟩)
  subst T
  have I := (Y.common h.feasible).at_first h.feasible (.inl ⟨Y.outer,rfl⟩)
  have I' := (Y.common h.feasible).swap.at_first h.feasible (.inl ⟨Y.outer,rfl⟩)
  rw [insert_comm] at I'
  have hjd := (X.near_iff h _ I (fun hh => (Y.common h.feasible).ne
    (congrArg X.entry hh.symm)) I').mp hm
  obtain ⟨j',hju,heq⟩ := mem_image.mp hjd
  obtain rfl := X.entry.injective heq
  exact X.sweep_tied h (j := j') ⟨hu,(mem_sdiff.mp hju).2,_,_,_,Y,rfl⟩ hv

include hi

theorem routed_buy (hu : i ∈ X.uSites) (hv : (v i).val < 36)
    (A : C.Giant (X.entry i) f g m a r j') (J : C.SideBase (X.entry i) f p b d t)
    (ho : t ∉ extended G F)
    (hm : ∀ w s b c T, ¬ M i w s b c T)
    {R : C.TicketSite (X.entry i)} {Y : C.MarkBuy}
    (hY : ∀ coin σ c T e k, C.Incidence (X.entry i) T e k → ¬ K.secured coin σ c T →
      Disjoint T (Y coin σ c) → R.Due T coin c ∨ ∃ l, C.Incidence (X.entry i) T f l) :
    X.SweepStep K X.paidSitesAll L M v i w R Q
      (fun s coin σ c => Y coin σ c ∪ X.routedOwn L Q i f w coin s c) := by
  refine ⟨fun coin _ c s T hh => False.elim (hm w s coin c T hh),?_⟩
  intro coin σ c s T e k I hd hn ha
  rcases hY coin σ c T e k I hn (ha.mono_right subset_union_left) with hh|⟨l,H⟩
  · exact .inr (.inr (.inl hh))
  obtain ⟨rfl,hx⟩ := X.routed_own_permit h K L Q H hd hn (ha.mono_right subset_union_right)
  have hs := A.single_partner h hx.1
  refine .inr (.inr (.inr ⟨hx.2.1,?_⟩))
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

