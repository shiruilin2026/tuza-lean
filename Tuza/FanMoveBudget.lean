import Tuza.FanMovePay
import Tuza.LatentBudget

/-! # Simultaneous regular, special, latent and reconfiguration savings -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) {p : ℝ}

include h hi
theorem with_moves (H : X.CanPay X.exceptMoves p) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) +
         (p + 116 * X.moveSites.card - 86 * X.remaining.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨A,ha,hr,hpay⟩ := X.move_rest h hi H
  let Y : X.Extra := fun _ _ _ => A
  have D : X.Remainder K X.noRequests Y := by
    constructor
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
  obtain ⟨P⟩ := X.plan_exists
  have hY : X.outside P Y ≤ 116 * X.simple.card + p + 116 * X.moveSites.card := by
    simp only [Y,outside,Fintype.expect_const,← sum_mul,P.law_total,one_mul]
    exact hpay
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P X.noRequests h hi D
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨X.combined K X.noRequests h hi D w π σ,R,
    fun c _ he hc => mem_union_right _ (hr c _ he hc),?_⟩
  have hp := X.regular_ledger K P X.noRequests h hi
  simp only [X.no_incoming,sum_const_zero,add_zero] at hp
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  linarith only [h₁,h₂,h₃,hp,hR,hw,hY]

omit h hi in
theorem inside_remaining : X.moveSites ⊆ X.remaining :=
  fun _ hh => (mem_sdiff.mp (mem_filter.mp hh).1).1

def further := X.otherSites \ X.moveSites
def furtherGap : ℝ := ∑ i ∈ X.further, (X.directPrice i - 86)

theorem further_budget :
    X.CanPay X.exceptMoves (86 * X.exceptMoves.card + X.furtherGap) := by
  have H := X.canPay_many X.further (fun i => {i}) X.directPrice
    (fun i _ => X.lower_price h hi i)
  have eq : X.further.biUnion (fun i => {i}) = X.further := by ext; simp
  rw [eq] at H
  have hc := (X.grouped_paid h hi).union H
  have hsub : X.groupedFans ⊆ X.exceptMoves := fun _ hs =>
    mem_sdiff.mpr ⟨X.grouped_remaining h hi hs,fun hg =>
      (mem_sdiff.mp (mem_filter.mp hg).1).2 hs⟩
  have heq : X.further = X.exceptMoves \ X.groupedFans := by
    ext i
    simp only [further,otherSites,exceptMoves,mem_sdiff]
    tauto
  rw [heq,union_sdiff_self_eq_union,union_eq_right.mpr hsub] at hc
  refine hc.weaken ?_
  have count := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add] at count
  simp only [furtherGap,heq,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [count]

end
end Tuza.ColorPlan.RegularIndex
