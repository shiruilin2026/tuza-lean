import Tuza.ActiveBill
import Tuza.BookEstimate

/-! # Removing sites with eligible selected contacts from the outstanding bill -/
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


def activeGap := ∑ i ∈ X.outsiders D, (X.activePrice D L i - 86)

def bookLaw : GroupLaw V :=
  fun S e f r => (S ∈ X.chosenY ∧ fanLaw C S e f r) ∨
    (S ∈ X.chosenK ∧ shortLaw C S e f r)

def debt := X.unpaid.filter fun i => ¬ X.ActiveOK X.pooled X.bookLaw i
def actualGap := ∑ i ∈ X.debt, (X.poolPrice X.pooled i - 86)

theorem debt_sub : X.debt ⊆ X.unpaid := filter_subset _ _

theorem actual_le : X.actualGap ≤ X.bookGap := by
  refine sum_le_sum_of_subset_of_nonneg X.debt_sub ?_
  intro i hi _
  exact sub_nonneg.mpr (mem_filter.mp hi).2.2.2.le

theorem actual_limit : X.actualGap ≤ 30 * X.debt.card := by
  have hh := sum_le_sum (s := X.debt) (f := fun i => X.poolPrice X.pooled i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pool_upper i])
  simpa [actualGap,mul_comm] using hh

theorem price_difference :
    X.bookGap - X.actualGap ≤ X.poolGap X.pooled - X.activeGap X.pooled X.bookLaw := by
  rw [bookGap,actualGap,← sum_sdiff_eq_sub X.debt_sub,poolGap,activeGap,← sum_sub_distrib]
  have hsub : X.unpaid \ X.debt ⊆ X.outsiders X.pooled := sdiff_subset.trans X.unpaid_smaller
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sub_nonneg.mpr (sub_le_sub (X.active_le _ _ i) le_rfl)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
  have ha : X.ActiveOK X.pooled X.bookLaw i :=
    by_contra fun he => hn (mem_filter.mpr ⟨hu,he⟩)
  linarith only [X.active_bound _ _ ha]

theorem group_members (K : C.BlockKit) {p : ℝ} (H : X.HeadGroup K P D L p) :
    X.HeadGroup K P D (fun S e f r => S ∈ D ∧ L S e f r) p := by
  obtain ⟨A,Q,ha,H⟩ := H
  refine ⟨A,Q,ha,?_⟩
  intro b σ c S hs T e k I hn hd
  obtain ⟨hb,U,f,r,J,he,hl,hu,hD,hq⟩ := H b σ c S hs T e k I hn hd
  exact ⟨hb,U,f,r,J,he,⟨hs,hl⟩,hu,hD,hq⟩

include h hi

theorem active_group [Nonempty V] (K : C.BlockKit) :
    X.HeadGroup K P X.pooled X.bookLaw (169/2 * X.chosenY.card + 86 * X.chosenK.card) := by
  obtain ⟨long,H⟩ := X.choose_Y
  obtain ⟨L⟩ := X.choose_K
  refine X.merge_head h P K (X.group_members P _ _ K (X.fan_group h hi P K long H))
    (X.group_members P _ _ K (X.short_group h hi P K L)) ?_
  rintro S T e f r J ⟨_,Y⟩ ⟨_,k,m,a,t,j,B,hn⟩
  apply hn
  rw [insert_comm]
  exact (AtY.restrictions h hi Y J).2.2.2 _ _ _ _ B.toShortSpoke


theorem actual_shortfall : X.activeGap X.pooled X.bookLaw ≤ X.actualGap + X.extraCredit := by
  linarith only [X.book_shortfall h hi,X.price_difference]

theorem active_count (hd : D ⊆ X.further.image X.entry) :
    X.fixedCost + (∑ i ∈ X.outsiders D, X.activePrice D L i) + 86 * D.card =
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.activeGap D L := by
  have hp := X.pool_count h hi D hd
  simp only [poolGap,activeGap,sum_sub_distrib,sum_const,nsmul_eq_mul] at hp ⊢
  linarith only [hp]

theorem active_solution (K : C.BlockKit) {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.HeadGroup K P D L p) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.activeGap D L + p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.settled_pool h hi P D L K hd H (q := X.activePrice D L)
    (fun i _ => X.assign_price h hi P D L i)
  have ht := X.pool_rest h hi K ha
  have hY : X.outside P (X.asExtra A) + X.totalOrders P Q ≤
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.activeGap D L +
        p - 86 * D.card := by
    rw [X.outside_mark]
    linarith only [hp,X.active_count h hi D L hd]
  obtain ⟨w,π,σ,hw⟩ := X.fix_auxiliary K P Q h hi ht
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨X.combined K Q h hi ht w π σ,R,
    fun c _ he hc => mem_union_right _ (hr σ c _ he hc),?_⟩
  have hl := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  unfold extraCredit
  unfold totalOrders at hY
  linarith only [h₁,h₂,h₃,hl,hR,hw,hY]

end
end Tuza.ColorPlan.RegularIndex
