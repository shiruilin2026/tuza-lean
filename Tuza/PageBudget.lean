import Tuza.PageOrdinary

/-! # Fixing the same auxiliary draw for every site -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
variable (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (H : GroupLaw V)

theorem price_draw {p : Fin (singleCount F) → ℝ} (H' : ∀ i ∈ (X.outsiders D), X.OnBill P D H i (p i)) :
    ∃ (Q : Fin (singleCount F) → X.Orders) (B : Fin (singleCount F) → SplitPurchase V)
      (s : Draw (ContactIndex V)), (∀ i ∈ (X.outsiders D), X.OnDraw D H i (Q i) (B i)) ∧
    X.totalOrders P (X.combineOrders (fun i : X.outsiders D => Q i)) +
      (72 * (𝔼 c, ((combine (X.outsiders D) B true s c).card : ℝ)) +
       44 * (𝔼 c, ((combine (X.outsiders D) B false s c).card : ℝ))) ≤ ∑ i ∈ (X.outsiders D), p i := by
  unfold OnBill at H'
  let : Nonempty X.Orders := ⟨X.noRequests⟩
  choose! Q B hp ha using H'
  have hh := X.combineOrders_price P (fun i : X.outsiders D => Q i)
  rw [sum_coe_sort (X.outsiders D) (fun i => X.totalOrders P (Q i))] at hh
  have hb := (Rat.cast_le (K := ℝ)).mpr (bill_combine (X.outsiders D) B)
  rw [Rat.cast_sum] at hb
  have hc := add_le_add hh hb
  rw [← sum_add_distrib] at hc
  have ht := hc.trans (sum_le_sum hp)
  rw [add_comm,← le_sub_iff_add_le,split_expectation] at ht
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty ht
  exact ⟨Q,B,s,ha,by rw [add_comm]; exact le_sub_iff_add_le.mp hs⟩

def DrawKept (Q : X.Orders) (A : Bool → (V → Bool) → Edges V) :=
  ∀ (K : C.BlockKit) b σ c, ∀ i ∈ X.outsideSites, X.entry i ∉ D → ∀ T e k,
    C.Incidence (X.entry i) T e k → ¬ C.Dispensable (X.entry i) T →
      ¬ K.secured b σ c T → Disjoint T (A b c) →
      (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
      ((b = false ∨ ¬ X.Delegates D H i T) ∧ ∃ U ∈ D, ¬C.Dispensable U T ∧ ∃ f r, C.Incidence U T f r)

include h

theorem pass_draw {Q : Fin (singleCount F) → X.Orders} {B : Fin (singleCount F) → SplitPurchase V}
    {A : Bool → (V → Bool) → Edges V} (ha : X.FixedPay A)
    (H' : ∀ i ∈ X.outsiders D, X.OnDraw D H i (Q i) (B i)) (s : Draw (ContactIndex V)) :
    X.DrawKept D H (X.combineOrders (fun i : X.outsiders D => Q i))
      (fun b c => A b c ∪ combine (X.outsiders D) B b s c) := by
  intro K b σ c i hi hout T e k I hd hn hdis
  have away (i) (hi : i ∈ X.outsiders D) : Disjoint T (B i b s c) :=
    (hdis.mono_right subset_union_right).mono_right (subset_biUnion_of_mem (fun i => B i b s c) hi)
  have inside (j) (hj : j ∈ X.outsideSites) (hu : X.entry j ∉ D) {f r}
      (J : C.Incidence (X.entry j) T f r) (hD : ¬C.Dispensable (X.entry j) T) :
      j ∈ X.outsiders D := by
    refine mem_filter.mpr ⟨?_,hu⟩
    by_contra hout
    exact ha K b σ c j hj hout T f r J hD hn (hdis.mono_right subset_union_left)
  have hi' := inside i hi hout I hd
  obtain ⟨hf,hg⟩ := H' i hi' K b σ c s T e k I hd hn (away i hi')
  by_cases ht : X.ToRegular i T
  · exact .inl ⟨ht,X.fulfill_lift (B := fun j : X.outsiders D => Q j) ⟨i,hi'⟩ hf⟩
  obtain ⟨⟨j,hj,hm,hD,f,r,J⟩,hG⟩ := hg ht
  rw [X.near_iff h D I hm J] at hG
  by_cases hu : X.entry j ∈ D
  · rw [ite_eq_left hu] at hG
    exact .inr ⟨hG,_,hu,hD,f,r,J⟩
  rw [ite_eq_right hu] at hG
  have hj' := inside j hj hu J hD
  have hg' := X.no_partner_regular h J hi (Ne.symm hm) (X.incident_meets I)
  have hb := ((H' j hj' K b σ c s T f r J hD hn (away j hj')).2 hg').2
  rw [X.near_iff h D J (Ne.symm hm) I,ite_eq_right hout] at hb
  change allow .mutual (X.splitSide j T) b (s T) at hb
  rw [X.split_opposite h I (X.incident_meets J) hm,mutual_exclusive] at hb
  exact False.elim (hb hG)

include hi

theorem draw_bill {p : Fin (singleCount F) → ℝ} (H' : ∀ i ∈ (X.outsiders D), X.OnBill P D H i (p i)) :
    ∃ Q A, X.DrawKept D H Q A ∧ (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
    72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) +
      X.totalOrders P Q ≤ X.fixedCost + ∑ i ∈ (X.outsiders D), p i := by
  obtain ⟨A,ha,hr,hp⟩ := X.fixed_pay h hi
  obtain ⟨Q,B,s,hB,hq⟩ := X.price_draw P D H H'
  refine ⟨_,_,X.pass_draw h D H ha hB s,fun c r h hr' => mem_union_left _ (hr c r h hr'),?_⟩
  have hh (b) : (𝔼 c, ((A b c ∪ combine (X.outsiders D) B b s c).card : ℝ)) ≤
      (𝔼 c, ((A b c).card : ℝ)) + 𝔼 c, ((combine (X.outsiders D) B b s c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  linarith only [hp,hq,hh true,hh false]

theorem paid_draw {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (H' : X.Team K P D H p) (B : ∀ i ∈ X.outsiders D, X.OnBill P D H i (q i)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.draw_bill h hi P D H B
  obtain ⟨Y,R,hY,hR⟩ := H'
  let W := fun j : Bool => if j then Q else R
  have ready (b σ c i) (hu : i ∈ X.outsideSites) (hout : X.entry i ∉ D) {T e k}
      (I : C.Incidence (X.entry i) T e k) (hd : ¬C.Dispensable (X.entry i) T)
      (hn : ¬K.secured b σ c T) (hdis : Disjoint T (A b c ∪ Y b σ c)) :
      X.ToRegular i T ∧ X.fulfills i T (X.combineOrders W) b := by
    rcases ha K b σ c i hu hout T e k I hd hn (hdis.mono_right subset_union_left) with hq|⟨hb,U,hU,hD,f,r,J⟩
    · exact ⟨hq.1,X.fulfill_lift (B := W) true hq.2⟩
    obtain ⟨rfl,S,e',t,M,rfl,hm,_⟩ := hR b σ c U hU T f r J hD hn
      (hdis.mono_right subset_union_right)
    obtain ⟨z,rfl⟩ := (X.mem _).mp M.left
    obtain ⟨j,rfl⟩ := (X.mem _).mp M.right
    have hji := X.other_unique h J (X.incident_meets (partner M h.feasible))
      (fun hh => (M.common h.feasible).ne (congrArg X.entry hh.symm))
      (X.incident_meets I) (fun hh => hout (hh ▸ hU))
    subst j
    exact False.elim ((hb.resolve_left (Ne.symm Bool.false_ne_true)) ⟨_,hU,_,_,_,M,rfl,hm⟩)
  refine ⟨X.combineOrders W,fun b σ c => A b c ∪ Y b σ c,?_,
    fun _ c _ he hc => mem_union_left _ (hr c _ he hc),?_⟩
  · intro b σ c i hu T e k I hd hn hdis
    by_cases hi' : X.entry i ∈ D
    case neg => exact ready b σ c i hu hi' I hd hn hdis
    obtain ⟨rfl,U,f,r,J,rfl,_,hout,hnd,hq⟩ := hR b σ c (X.entry i) hi' T e k I hd hn
      (hdis.mono_right subset_union_right)
    obtain ⟨j,rfl⟩ := (X.mem _).mp J.right
    by_cases hj : j ∈ X.sites
    · let z : X.sites := ⟨j,hj⟩
      have ht : X.Target i {e,f,r} z f e r :=
        ⟨J.flip.common h.feasible,insert_comm _ _ _⟩
      refine ⟨⟨z,_,_,_,ht⟩,?_⟩
      intro z' a d t ht' w
      obtain ⟨he,hf,hg,hr'⟩ := X.targets_unique h hi ht ht'
      rw [← he,← hf,← hg]
      exact X.combineOrders_sub W false w z f true (hq z rfl w)
    have hj' : j ∈ X.outsideSites := mem_sdiff.mpr ⟨mem_univ _,hj⟩
    have hm := (ready true σ c j hj' hout (partner J h.feasible) hnd hn hdis).1
    have hne : i ≠ j := fun h' => (J.common h.feasible).ne (congrArg X.entry h')
    exact False.elim (X.no_partner_regular h (partner J h.feasible) hu hne (X.incident_meets I) hm)
  have hc := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) (fun b _ => A b) Y)
  rw [Rat.cast_add] at hc
  have he : (markBill (C := C) (fun b _ => A b) : ℝ) =
      72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) := by
    simp only [markBill,Fintype.expect_const]
    simp [Fintype.expect_eq_sum_div_card]
  rw [he] at hc
  unfold W
  linarith only [hc,hp,hY,X.paired_price P Q R]


theorem simultaneous {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (A : X.PageTeam P K D L p)
    (B : ∀ i ∈ X.outsiders D, X.PageBill P D L i (q i)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨u,hu,ha⟩ := A
  unfold PageBill at B
  choose! v hv hb using B
  have hh : (𝔼 w, ((∑ i ∈ X.outsiders D, v i w) + u w)) ≤
      (∑ i ∈ X.outsiders D, q i) + p := by
    rw [expect_add_distrib,expect_sum_comm]
    exact add_le_add (sum_le_sum hv) hu
  obtain ⟨w,_,hw⟩ := exists_le_of_expect_le univ_nonempty hh
  obtain ⟨Q,Y,hY,hR,hp⟩ := X.paid_draw h hi P K D (L w) (q := fun i => v i w)
    (ha w) (fun i hi => hb i hi w)
  exact ⟨Q,Y,hY,hR,by linarith only [hw,hp]⟩

end
end Tuza.ColorPlan.RegularIndex
