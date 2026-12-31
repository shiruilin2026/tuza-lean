import Tuza.PrimeRebateStep

/-! # Using a joint purchase to discharge outside duties -/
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


variable (R' : ∀ i, C.TicketSite (X.entry i))
  (Q' : Fin (singleCount F) → X.Orders)
  (B' : Fin (singleCount F) → Draw (ContactIndex V) → C.MarkBuy)
  (s : Draw (ContactIndex V))


include h hi

theorem assemble_rebate {p : ℝ} (H' : X.CareTeam K P D H (X.rebateList (X.outsiders D) R') p)
    (B : ∀ Y : C.MarkBuy, SuppliesFree K Y → ∀ i ∈ X.outsiders D,
      X.ClaimDraw K D H i (R' i) (Q' i) (fun r b σ c => X.packDraw D B' r b σ c ∪ Y b σ c)) :
    ∃ Q A, X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      (markBill (C := C) A : ℝ) + X.totalOrders P Q ≤
        X.fixedCost + X.outsidePrice P D Q' B' s + p := by
  obtain ⟨A,hA,hr,hp⟩ := X.fixed_pay h hi
  obtain ⟨Y,R,hY,hc,hR⟩ := H'
  let Q := X.combineOrders (fun i : X.outsiders D => Q' i)
  have hf : SuppliesFree K Y :=
    fun σ c T hu ht => hc true σ c T (.inr ⟨rfl,hu,ht⟩)
  have hc' : Honors K Y (X.claimList (X.outsiders D) R') :=
    fun b σ c T hT => hc b σ c T (.inl hT)
  have ha' := X.pass_claim h K D H R' Q'
    (fun _ r b σ c => X.packDraw D B' r b σ c ∪ Y b σ c) s hA hc' (B Y hf)
  have ha : X.DrawClose K D H Q
      (fun b σ c => (A b c ∪ X.packDraw D B' s b σ c) ∪ Y b σ c) := by
    intro b σ c i hi hd T e f I hT hn hh
    apply ha' b σ c i hi hd T e f I hT hn
    refine hh.mono_right (union_subset (union_subset ?_ ?_) subset_union_right)
    · exact subset_union_left.trans subset_union_left
    exact biUnion_subset.mpr fun _ _ => union_subset
      (subset_union_right.trans subset_union_left) subset_union_right
  let W := fun j : Bool => if j then Q else R
  have ready (b σ c i) (hu : i ∈ X.outsideSites) (hout : X.entry i ∉ D) {T e k}
      (I : C.Incidence (X.entry i) T e k) (hd : ¬C.Dispensable (X.entry i) T)
      (hn : ¬K.secured b σ c T) (hdis : Disjoint T ((A b c ∪ X.packDraw D B' s b σ c) ∪ Y b σ c)) :
      X.ToRegular i T ∧ X.fulfills i T (X.combineOrders W) b := by
    rcases ha b σ c i hu hout T e k I hd hn hdis with hq|⟨hb,U,hU,hD,f,r,J⟩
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
  refine ⟨X.combineOrders W,fun b σ c => (A b c ∪ X.packDraw D B' s b σ c) ∪ Y b σ c,?_,
    fun _ c _ he hc => mem_union_left _ (mem_union_left _ (hr c _ he hc)),?_⟩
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
  let F' : C.MarkBuy := fun b _ => A b
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) F' (X.packDraw D B' s))
  have h₂ := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C)
    (fun b σ c => A b c ∪ X.packDraw D B' s b σ c) Y)
  rw [Rat.cast_add] at h₁ h₂
  have he : (markBill (C := C) F' : ℝ) ≤ X.fixedCost := by
    simp only [F',markBill,Fintype.expect_const]
    simpa [Fintype.expect_eq_sum_div_card] using hp
  have h₃ := X.packDraw_bound P D Q' B' s
  unfold W
  unfold F' at h₁ he
  unfold Q
  linarith only [h₁,h₂,h₃,he,hY,X.paired_price P (X.combineOrders fun i : X.outsiders D => Q' i) R]

end
end Tuza.ColorPlan.RegularIndex
