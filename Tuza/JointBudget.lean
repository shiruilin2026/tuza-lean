import Tuza.SitePayment

/-! # Combining disjoint classes with regular payments -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) {p : ℝ}

theorem at_single (hf : IsFeasible (triangles G) F) (ht : T ∈ triangles G) (hc : C.Contact T)
    (ha : {S} ∈ F) (hit : ¬ Disjoint T S) : ∃ e k, C.Incidence S T e k := by
  obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp hit
  obtain ⟨r,_,hr,b,hb,c,hc',heq,_⟩ := id hc
  obtain ⟨q,hq⟩ := C.tag_of_red hr
  have hrA : r ∉ S := fun hr' =>
    C.red_out hf hr (IsFeasible.single_sub (C.single_ordinary ha) hr')
  refine ⟨a,q,ht,hc,haa,?_⟩
  rw [heq,mem_insert,mem_insert,mem_singleton] at hat
  rcases hat with rfl | rfl | rfl
  · exact ⟨hb,c,hc',r,hr,hq,heq⟩
  · exact ⟨hc',b,hb,r,hr,hq,heq.trans (insert_comm _ _ _)⟩
  exact False.elim (hrA haa)

include h hi
theorem build_remainder (H : X.CanPay X.outsideSites p) (P : X.Plans) :
    ∃ Y : X.Extra, X.Remainder K X.noRequests Y ∧ X.outside P Y ≤ p := by
  obtain ⟨A,ha,hpay⟩ := H
  refine ⟨fun _ _ _ => A,⟨?_,?_⟩,?_⟩
  · intro w π σ b c T ht hc hm hn
    obtain ⟨S,hS,hit,hd⟩ := (ColorPlan.structural h hi).kept ht hc
    obtain ⟨e,k,H⟩ := at_single h.feasible ht hc hS hit
    obtain ⟨i,rfl⟩ := (X.mem _).mp hS
    have hu : i ∈ X.outsideSites :=
      mem_sdiff.mpr ⟨mem_univ _,fun hi' => hn ⟨i,hi'⟩ _ _ H⟩
    exact ha K b σ c i hu T e k H hd hm
  · intro w π σ b c s _ U e f r W hn he hf _ hr
    obtain ⟨j,rfl⟩ := (X.mem _).mp W.second
    have hu : j ∈ X.outsideSites :=
      mem_sdiff.mpr ⟨mem_univ _,fun hj => hn ⟨j,hj⟩ rfl⟩
    obtain ⟨R,hs⟩ := (X.site s).exists_regular h hi
    have hw : ¬Disjoint ({e,f,r} : Edges V) (X.single s) :=
      not_disjoint_iff.mpr ⟨e,by simp,W.left⟩
    have hg := C.guard h hi hs W.second W.ne hw
    obtain ⟨a,k,D⟩ := at_single h.feasible W.triad (W.contact h.feasible)
      W.second (not_disjoint_iff.mpr ⟨f,by simp,W.right⟩)
    exact ha K b σ c j hu _ a k D hg (active_not_paid h K W he hf hr)
  · simp only [outside,Fintype.expect_const,← sum_mul,P.law_total,one_mul]
    exact hpay

theorem joint_budget (H : X.CanPay X.remaining p) :
    ∃ (A : C.Corrections K) (R : Repairs G F),
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 +
          14 * X.freeSites.card + 6 * X.closed.card ≤
       86 * (singleCount F : ℝ) + (p - 86 * X.remaining.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  have eq : X.simple ∪ X.remaining = X.outsideSites := by
    ext i
    have hu : i ∈ X.sites → i ∈ X.strong := fun hh => X.regular_strong hh
    simp only [simple,remaining,outsideSites,mem_union,mem_sdiff,mem_univ,true_and]
    tauto
  have hA := (X.canPay_simple h hi).union H
  rw [eq] at hA
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨Y,D,hY⟩ := X.build_remainder h hi K hA P
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P X.noRequests h hi D
  obtain ⟨R,hR⟩ := X.strong_repair h hi P
  refine ⟨X.combined K X.noRequests h hi D w π σ,R,?_⟩
  have hp := X.regular_ledger K P X.noRequests h hi
  simp only [X.no_incoming,sum_const_zero,add_zero] at hp
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  have hh := (Nat.cast_le (α := ℝ)).mpr
    (X.card_closed.trans (card_le_card C.closedStrong_subset))
  linarith only [hh,h₁,h₂,h₃,hp,hR,hw,hY]

end
end Tuza.ColorPlan.RegularIndex
