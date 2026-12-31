import Tuza.UnsharedInternal
import Tuza.MultipleContract

/-! # Only the heads branch needs protection against outside requests -/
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

variable (M : Contract C)

def UHeadPaid (i : Fin (singleCount F)) (f : Sym2 V) :=
  ∀ T ∈ C.basicTriangles f, (X.ToRegular i T ∨ X.Near X.uBoundary i T) →
    X.SponsoredHead D M T

def uOwn (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V) :
    SplitPurchase V :=
  fun coin s c => if coin then X.keptLong X.uBoundary uSilent Q i f w true s c
    else longCross f c

include h

theorem u_own_rate (hf : f ∈ X.entry i)
    (hx : 3/8 ≤ X.savingLong X.uBoundary uSilent Q i f true) :
    (𝔼 w, Tuza.Requests.bill (X.uOwn Q i f w)) ≤ 89/2 := by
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
  linarith only [hq,hx]

theorem u_own_permit {w : JointDraw V} {s : Draw (ContactIndex V)} {c : V → Bool}
    {σ : C.B → Fin 3} {coin : Bool}
    (H : C.Incidence (X.entry i) T f k)
    (hd : ¬C.Dispensable (X.entry i) T) (hn : ¬K.secured coin σ c T)
    (ha : Disjoint T (X.uOwn Q i f w coin s c)) :
    coin = true ∧ X.longPermit X.uBoundary uSilent Q i f w true s T := by
  have hec := (H.unpaid hn).1
  cases coin
  · have hf : f ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := H; simp
    exact False.elim (disjoint_left.mp ha hf (by simp [uOwn,longCross,crossing,hec]))
  refine ⟨rfl,?_⟩
  by_contra hv
  obtain ⟨ht,_,_,_,p,hp',r,hr,_,rfl⟩ := H
  have hfc : Cut.same c p = false :=
    Bool.eq_false_iff.mpr (fun hh => hn ⟨p,by simp,.inl ⟨hp',hh⟩⟩)
  have hrc := Trial.red_same ht hec hfc
  have hm := red_unpaid h.feasible hr hrc (K := K) (b := true) (σ := σ)
    (fun hh => hn ⟨r,by simp,.inr hh⟩)
  have ht' : longTake f (X.refusals X.uBoundary uSilent Q i f w true s) c :=
    ⟨p,mem_filter.mpr ⟨hp',r,hr,hm,ht,hd,hv⟩,hec,hfc⟩
  exact disjoint_left.mp ha (by simp : f ∈ _) (by simp [uOwn,keptLong,ht'])

include hi

theorem giant_funded (H : X.GiantLong i f) (hp : X.UHeadPaid X.paidSitesAll M i f)
    (hm : ∀ w s b c T, ¬ M i w s b c T) :
    X.NetClaim K P X.paidSitesAll L M i 84 := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  have hx := X.u_internal_floor h hi H
  obtain ⟨g,m,r,a,j',p,b,d,t,E,J,ho,hp',hl⟩ := H
  obtain ⟨R,Y,hr,hprice,hY⟩ := E.short_receipt h J ho K hp' hl
  have hc : X.AllowedHeads i (C.basicTriangles f) := by
    refine X.basic_guarded h rfl E.first ?_
    intro U e k W hk hd
    exact E.guard_addition h hi W hk hd J.edge J.other (J.exterior ho)
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun coin σ c => Y coin σ c ∪ X.uOwn Q i f w coin s c
  apply X.contract_net
  refine ⟨R,fun _ => X.noRequests,B,?_,?_,hr.safe⟩
  · have hb (w) : (𝔼 s, markBill (C := C) (B w s)) ≤ markBill (C := C) Y +
        Tuza.Requests.bill (X.uOwn Q i f w) := by
      have hh := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) Y (fun coin _ c => X.uOwn Q i f w coin s c)
      rwa [expect_add_distrib,Fintype.expect_const,mark_splits] at hh
    have hu := expect_le_expect (s := univ) (fun w _ => hb w)
    rw [expect_add_distrib,Fintype.expect_const] at hu
    have hz : (𝔼 w, 𝔼 s, markBill (C := C) (B w s)) + R.fee ≤ 84 := by
      linarith only [hu,hprice,X.u_own_rate h Q E.first hx]
    have hq := (Rat.cast_le (K := ℝ)).mpr hz
    rw [Rat.cast_add] at hq
    simp only [ClaimCost,X.no_orders,zero_add]
    simpa [Fintype.expect_eq_sum_div_card] using hq
  intro w
  refine ⟨fun coin _ c s T hh => False.elim (hm w s coin c T hh),?_⟩
  intro coin σ c s T e k I hd hn ha
  rcases hY coin σ c T e k I hn (ha.mono_right subset_union_left) with hh|⟨k',H⟩
  · exact .inr (.inr (.inl hh))
  obtain ⟨rfl,hp'⟩ := X.u_own_permit h K Q H hd hn (ha.mono_right subset_union_right)
  by_cases ht : X.ToRegular i T ∨ X.Near X.uBoundary i T
  · exact .inl (hp T hp'.1 ht w s c)
  obtain ⟨hr,hh⟩ := not_or.mp ht
  have hfar : ¬ X.Near X.paidSitesAll i T := by
    rintro ⟨j,hj,hj',hm⟩
    exact hh ⟨_,hj,X.u_near hj',hm⟩
  have heq := hp'.2.2 hr
  rw [ite_eq_right hh] at heq
  refine .inr (.inr (.inr ⟨fun z e f r H => False.elim (hr ⟨_,_,_,_,H⟩),
    fun _ => ⟨(X.adjacent_iff h I (E.single_partner h hp'.1) hr).mpr ?_,by rwa [ite_eq_right hfar]⟩⟩))
  intro hd'
  simpa [Near] using hc T hp'.1 I hd hd'

end
end Tuza.ColorPlan.RegularIndex
