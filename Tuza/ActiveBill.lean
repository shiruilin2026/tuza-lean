import Tuza.ActiveDraw

/-! # Settling ordinary payments and a group with a restricted rule on heads -/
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
variable (D : Finset (Edges V)) (L : GroupLaw V)


include h hi

theorem active_bill (hd : D ⊆ X.further.image X.entry) {p : Fin (singleCount F) → ℝ} (H : ∀ i ∈ (X.outsiders D), X.Assigned P D L i (p i)) :
    ∃ Q A, X.Settles D L Q A ∧ (∀ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true c) ∧
    72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) +
      X.totalOrders P Q ≤ X.fixedCost + ∑ i ∈ (X.outsiders D), p i := by
  have hv : ∀ U ∈ D, {U} ∈ F := by
    intro U hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hd hu)
    exact X.entry_single _
  obtain ⟨A,ha,hr,hp⟩ := X.fixed_pay h hi
  obtain ⟨Q,B,s,hB,hq⟩ := X.assigned_draw P D L H
  refine ⟨_,_,X.assigned_settles h D L hv ha hB s,fun c r h hr' => mem_union_left _ (hr c r h hr'),?_⟩
  have hh (b) : (𝔼 c, ((A b c ∪ combine (X.outsiders D) B b s c).card : ℝ)) ≤
      (𝔼 c, ((A b c).card : ℝ)) + 𝔼 c, ((combine (X.outsiders D) B b s c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  linarith only [hp,hq,hh true,hh false]

variable (K : C.BlockKit)

theorem settled_pool (hd : D ⊆ X.further.image X.entry) {p : ℝ} {q : Fin (singleCount F) → ℝ}
    (H : X.HeadGroup K P D L p) (B : ∀ i ∈ X.outsiders D, X.Assigned P D L i (q i)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, q i) + p := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.active_bill h hi P D L hd B
  obtain ⟨Y,R,hY,hR⟩ := H
  let W := fun j : Bool => if j then Q else R
  have ready (b σ c i) (hu : i ∈ X.outsideSites) (hout : X.entry i ∉ D) {T e k}
      (I : C.Incidence (X.entry i) T e k) (hd : ¬C.Dispensable (X.entry i) T)
      (hn : ¬K.secured b σ c T) (hdis : Disjoint T (A b c ∪ Y b σ c)) :
      X.ToRegular i T ∧ X.fulfills i T (X.combineOrders W) b := by
    rcases ha K b σ c i hu hout T e k I hd hn (hdis.mono_right subset_union_left) with hq|⟨hb,U,hU,f,r,J⟩
    · exact ⟨hq.1,X.fulfill_lift (B := W) true hq.2⟩
    obtain ⟨rfl,S,e',t,M,rfl,hm,_⟩ := hR b σ c U hU T f r J hn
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
    obtain ⟨rfl,U,f,r,J,rfl,_,hout,hnd,hq⟩ := hR b σ c (X.entry i) hi' T e k I hn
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

end
end Tuza.ColorPlan.RegularIndex
