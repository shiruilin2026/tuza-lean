import Tuza.LocalCareJoined
import Tuza.JointClaims

/-! # Accounting for shared protection between the sites outside the priority groups -/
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
  (t : Fin (singleCount F) → Draw (ContactIndex V) → C.MarkTally)


include h hi

theorem assemble_shared_local {p n : ℝ}
    (H' : X.LocalCare K P D H (X.claimList (X.outsiders D) R') p 19 n)
    (hl : ∀ i ∈ X.outsiders D, C.MarkBound (B' i s) (t i s) 21 2)
    (B : ∀ i ∈ X.outsiders D, X.ClaimDraw K D H i (R' i) (Q' i) (X.packDraw D B')) :
    ∃ Q A u, C.MarkBound A u 21 (X.fixedTeamTerms + (X.outsiders D).card * 2 + n) ∧
      X.Resolves K Q A ∧ (∀ σ c, ∀ r ∈ X.moveReds, Cut.same c r = true → r ∈ A true σ c) ∧
      C.tallyWeight u + X.totalOrders P Q ≤
        X.fixedCost + (∑ i ∈ X.outsiders D, (C.tallyWeight (t i s) + X.totalOrders P (Q' i))) + p := by
  obtain ⟨A,u,hA,hr,hlA,hp⟩ := X.fixed_team_items h hi
  obtain ⟨Y,R,y,hlY,hY,hc,hR⟩ := H'
  let Q := X.combineOrders (fun i : X.outsiders D => Q' i)
  have ha' := X.pass_claim h K D H R' Q' (fun _ => X.packDraw D B') s hA hc B
  have ha : X.DrawClose K D H Q
      (fun b σ c => (A b c ∪ X.packDraw D B' s b σ c) ∪ Y b σ c) := by
    intro b σ c i hi hd T e f I hT hn hh
    apply ha' b σ c i hi hd T e f I hT hn
    refine hh.mono_right (union_subset_union (union_subset_union (Subset.refl _) ?_) (Subset.refl _))
    exact biUnion_subset.mpr fun _ _ => Subset.refl _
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
  let F' : C.MarkBuy := fun b _ => A b
  let v : C.MarkTally := fun b _ c => if b then u c else (A false c).card
  have hv : C.MarkBound F' v 7 X.fixedTeamTerms := MarkBound.of_counts (fun _ => hlA)
  have ht := MarkBound.pack (C:=C) (Y:=fun i : X.outsiders D => B' i s)
    (u:=fun i : X.outsiders D => t i s) (N:=fun _ => (2:ℝ)) (fun i => hl i i.property)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at ht
  refine ⟨X.combineOrders W,_,_,(hv.union ht).union hlY,?_,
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
  have hf : C.tallyWeight v ≤ X.fixedCost := by
    simp only [v,tallyWeight,↓reduceIte,Bool.false_eq_true,Fintype.expect_const]
    exact hp
  rw [C.tally_add,C.tally_add,C.tally_sum (fun i : X.outsiders D => t i s),
    sum_coe_sort (X.outsiders D) (fun i => C.tallyWeight (t i s)),sum_add_distrib]
  have hq := X.combineOrders_price P (fun i : X.outsiders D => Q' i)
  rw [sum_coe_sort (X.outsiders D) (fun i => X.totalOrders P (Q' i))] at hq
  unfold W
  have hw := X.paired_price P Q R
  unfold Q at hw ⊢
  linarith only [hw,hq,hf,hY]

end
end Tuza.ColorPlan.RegularIndex

