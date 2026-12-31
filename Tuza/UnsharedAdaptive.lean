import Tuza.UnsharedPressure

/-! # A single purchase for all refused offers, conditional on the full joint draw -/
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
variable (Q : X.Orders)

def longPermit (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V)
    (coin : Bool) (s : Draw (ContactIndex V)) (T : Edges V) :=
  T ∈ C.basicTriangles f ∧ X.fulfills i T Q coin ∧
    (¬ X.ToRegular i T → if X.Near D i T then coin = false ∨ ¬ X.Delegates D (L w) i T
      else X.grants i T coin s)

def refusals (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V)
    (coin : Bool) (s : Draw (ContactIndex V)) :=
  C.blue.filter fun p => ∃ r, C.Red r ∧ C.NeedsPayment coin r ∧ {f,p,r} ∈ triangles G ∧
    ¬ C.Dispensable (X.entry i) {f,p,r} ∧ ¬ X.longPermit D L Q i f w coin s {f,p,r}

theorem refusal_tests (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V)
    (coin : Bool) (s : Draw (ContactIndex V)) :
    C.Tests f (X.refusals D L Q i f w coin s) := by
  intro p hp
  obtain ⟨hp,r,hr,_,ht,_⟩ := mem_filter.mp hp
  exact ⟨hp,_,hr,ht⟩

def keptLong (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V) :
    SplitPurchase V :=
  fun coin s c => if longTake f (X.refusals D L Q i f w coin s) c then {f} else ∅

def savingLong (i : Fin (singleCount F)) (f : Sym2 V) (coin : Bool) : ℚ :=
  𝔼 w, 𝔼 s, halfPow (X.refusals D L Q i f w coin s).card

def needLong (i : Fin (singleCount F)) (f : Sym2 V) : ℚ :=
  58 - 36 * X.savingLong D L Q i f true - 22 * X.savingLong D L Q i f false

theorem need_cap (i : Fin (singleCount F)) (f : Sym2 V) :
    X.needLong D L Q i f ≤ 58 := by
  have hn (b) : 0 ≤ X.savingLong D L Q i f b :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => Credits.halfPow_nonneg _
  unfold needLong
  linarith only [hn true,hn false]

include h
theorem refusal_price (hf : f ∈ X.entry i) :
    (𝔼 w, Tuza.Requests.bill (X.keptLong D L Q i f w)) ≤ X.needLong D L Q i f := by
  have he := h.feasible.occupied_edges (IsFeasible.single_sub (X.entry_single i) hf)
  have hp (w b s) : (𝔼 c, ((X.keptLong D L Q i f w b s c).card : ℚ)) ≤
      1/2 - halfPow (X.refusals D L Q i f w b s).card / 2 := by
    have hm := longTake_bound h.feasible he (X.refusal_tests D L Q i f w b s)
    rw [Credits.halfPow_succ] at hm
    refine le_trans ?_ hm
    refine expect_le_expect fun c _ => ?_
    by_cases H : longTake f (X.refusals D L Q i f w b s) c <;> simp [keptLong,H]
  let Z (w b) := 𝔼 s, 𝔼 c, ((X.keptLong D L Q i f w b s c).card : ℚ)
  have hb (w) : Tuza.Requests.bill (X.keptLong D L Q i f w) =
      72 * Z w true + 44 * Z w false := branches (Z w)
  have hq (b) : (𝔼 w, Z w b) ≤ 1/2 - X.savingLong D L Q i f b / 2 := by
    rw [savingLong,expect_div,← Fintype.expect_const (ι := JointDraw V) (1/2 : ℚ),
      ← expect_sub_distrib]
    refine expect_le_expect fun w _ => ?_
    rw [expect_div,← Fintype.expect_const (ι := Draw (ContactIndex V)) (1/2 : ℚ),
      ← expect_sub_distrib]
    exact expect_le_expect fun s _ => hp w b s
  simp only [hb,expect_add_distrib,←mul_expect,needLong]
  linarith only [hq true,hq false]

theorem dynamic_list (hf : f ∈ X.entry i)
    (hp : ∀ T ∈ C.basicTriangles f, SinglePartner F (X.entry i) T)
    (hc : X.AllowedHeads i (C.basicTriangles f)) :
    X.PartialBill K P D L i (fun _ T => ∃ k, C.Incidence (X.entry i) T f k)
      (X.totalOrders P Q + (↑(X.needLong D L Q i f) : ℝ)) := by
  refine ⟨Q,X.keptLong D L Q i f,add_le_add le_rfl
      ((Rat.cast_le (K := ℝ)).mpr (X.refusal_price h D L Q hf)),?_⟩
  rintro w b σ c s T e k I hd hn ha ⟨l,H⟩
  have hh : X.longPermit D L Q i f w b s T := by
    by_contra hv
    have hec := (H.unpaid hn).1
    obtain ⟨ht,_,_,_,p,hp',r,hr,_,rfl⟩ := H
    have hfc : Cut.same c p = false :=
      Bool.eq_false_iff.mpr (fun hh => hn ⟨p,by simp,.inl ⟨hp',hh⟩⟩)
    have hrc := Trial.red_same ht hec hfc
    have hm := red_unpaid h.feasible hr hrc (K := K) (b := b) (σ := σ)
      (fun hh => hn ⟨r,by simp,.inr hh⟩)
    have ht' : longTake f (X.refusals D L Q i f w b s) c :=
      ⟨p,mem_filter.mpr ⟨hp',r,hr,hm,ht,hd,hv⟩,hec,hfc⟩
    exact disjoint_left.mp ha (by simp : f ∈ _) (by simp [keptLong,ht'])
  refine ⟨hh.2.1,fun ht => ⟨(X.adjacent_iff h I (hp T hh.1) ht).mpr ?_,hh.2.2 ht⟩⟩
  intro hm
  simpa [Near] using hc T hh.1 I hd hm

end
end Tuza.ColorPlan.RegularIndex
