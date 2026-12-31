import Tuza.PoolRemainder
import Tuza.MoveSettlement

/-! # Combining group payments with all regular orders -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (D : Finset (Edges V))
def poolGap := ∑ i ∈ X.outsiders D, (X.poolPrice D i - 86)

theorem outsiders_count (hd : D ⊆ X.further.image X.entry) :
    (X.outsiders D).card + D.card = X.further.card := by
  have he : (X.outsiders D).image X.entry = X.further.image X.entry \ D := by
    ext S
    simp only [mem_image,outsiders,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨i,⟨hi,ho⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,ho⟩
    rintro ⟨⟨i,hi,rfl⟩,ho⟩
    exact ⟨i,⟨hi,ho⟩,rfl⟩
  rw [← card_image_of_injective _ X.entry.injective,he,card_sdiff_add_card_eq_card hd,
    card_image_of_injective _ X.entry.injective]

include h hi

theorem pool_count (hd : D ⊆ X.further.image X.entry) :
    X.fixedCost + (∑ i ∈ X.outsiders D, X.poolPrice D i) + 86 * D.card =
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.poolGap D := by
  have hp := X.fixed_count h hi
  have hc := congrArg (Nat.cast : ℕ → ℝ) (X.outsiders_count D hd)
  rw [Nat.cast_add] at hc
  simp only [routeGap,poolGap,sum_sub_distrib,sum_const,nsmul_eq_mul] at hp ⊢
  linarith only [hp,hc]

theorem pool_solution (K : C.BlockKit) {L : GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : X.HeadGroup K P D L p) :
    ∃ (A : C.Corrections K) (R : Repairs G F), A.Buys X.moveReds ∧
      A.weight - 36 * C.specialSingles.card + (X.sites.card : ℝ)/4 + X.extraCredit ≤
       86 * (singleCount F : ℝ) + (X.poolGap D + p - 86 * D.card + 30 * X.moveSites.card) +
         44 * ((R.omitEdges.card : ℝ) - R.buy.card) := by
  obtain ⟨Q,A,ha,hr,hp⟩ := X.paid_pool h hi P D K H (q := X.poolPrice D)
    (fun i _ => X.contribute_price h hi P D i)
  have ht := X.pool_rest h hi K ha
  have hY : X.outside P (X.asExtra A) + X.totalOrders P Q ≤
      116 * X.simple.card + 86 * X.remaining.card + 30 * X.moveSites.card + X.poolGap D +
        p - 86 * D.card := by
    rw [X.outside_mark]
    linarith only [hp,X.pool_count h hi D hd]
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

namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}


open Components
namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (X : C.RegularIndex) (hi : C.DistinctInputs)
    (hr : C.release.card = (supplement G O).card)
include hm hi hr

theorem pool_estimate (D : Finset (Edges V)) {L : ColorPlan.RegularIndex.GroupLaw V} {p : ℝ}
    (hd : D ⊆ X.further.image X.entry) (H : ∀ K P, X.HeadGroup K P D L p) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card ≤
    392 * (packingNumber G : ℝ) + X.poolGap D + p - 86 * D.card := by
  obtain ⟨K⟩ := C.blockKit N.optimal.feasible
  obtain ⟨P⟩ := X.plan_exists
  obtain ⟨A,R,hA,hw⟩ := X.pool_solution N.optimal hi P D K hd (H K P)
  have hc := N.moved_inequality hb hm K X.moves hi A hA R
  rw [X.changed_count N.optimal] at hc
  have hs := (Nat.cast_le (α := ℝ)).mpr N.supplement_bound
  rw [← hr,Nat.cast_add] at hs
  linarith only [hc,hw,hs]

theorem book_estimate (D U : Finset (Edges V)) (long : Edges V → Sym2 V)
    (H : ∀ S ∈ D, C.AtY S (long S)) (L : C.KLabels U)
    (hd : D ∪ U ⊆ X.further.image X.entry) (dis : Disjoint D U) :
    160 * (coveringNumber G : ℝ) + 128 * (deficit (triangles G) : ℝ) +
      14 * C.release.card + (X.sites.card : ℝ)/4 + X.extraCredit + 6 * X.moveSites.card +
      3/2 * D.card ≤ 392 * (packingNumber G : ℝ) + X.poolGap (D ∪ U) := by
  have ht := N.pool_estimate hb hm X hi hr _ hd (fun K P => X.book_group N.optimal hi P K long H L)
  rw [card_union_of_disjoint dis,Nat.cast_add] at ht
  linarith only [ht]

end NormalBlocks
end
end Tuza
