import Tuza.DuoCrossHole

/-! # Double counting with an extra unit for sites carrying two opposing priorities -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


namespace RegularIndex
open scoped Classical
variable (X : C.RegularIndex)

def costlyDuos : SiteSet F := univ.filter fun i => C.DuoExpensive (X.entry i)

def costlyOn (a : Sym2 V) : SiteSet F :=
  X.costlyDuos.filter fun i => C.DuoCross (X.entry i) a ∧ C.DuoHole a

include h hi

theorem costly_sub : X.costlyDuos ⊆ X.crossedSites := by
  intro i hi'
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi').2 : C.DuoExpensive _).holes h hi |>.1⟩

theorem crossed_twelve (a : Sym2 V) :
    3 * (X.crossedOn a).card + (X.costlyOn a).card ≤ 12 := by
  by_cases hh : C.DuoHole a
  · have hs : X.costlyOn a ⊆ X.crossedOn a := by
      intro i hi'
      obtain ⟨hm,hn,_⟩ := mem_filter.mp hi'
      exact mem_filter.mpr ⟨X.costly_sub h hi hm,hn⟩
    have hb := card_le_card hs
    have hu := X.crossed_three h hi a hh
    omega
  have hu : X.costlyOn a = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun _ hi' => hh (mem_filter.mp hi').2.2
  rw [hu,card_empty]
  have := X.crossed_four h hi a
  omega

theorem crossed_weighted : 3 * X.crossedSites.card + X.costlyDuos.card ≤ 6 * C.release.card := by
  have hA : ∑ _i ∈ X.crossedSites, 2 ≤ ∑ a ∈ releasedEdges C, (X.crossedOn a).card := by
    have hn : ∀ i ∈ X.crossedSites,
        2 ≤ ((releasedEdges C).filter (C.DuoCross (X.entry i))).card :=
      fun i hi' => ((mem_filter.mp hi').2 : C.CrossedPair _).crosses h hi (X.entry_single i)
    refine (sum_le_sum hn).trans ?_
    simp only [crossedOn,card_filter]
    rw [sum_comm]
  have hB : ∑ _i ∈ X.costlyDuos, 2 ≤ ∑ a ∈ releasedEdges C, (X.costlyOn a).card := by
    have hn : ∀ i ∈ X.costlyDuos,
        2 ≤ ((releasedEdges C).filter fun a => C.DuoCross (X.entry i) a ∧ C.DuoHole a).card :=
      fun i hi' => (((mem_filter.mp hi').2 : C.DuoExpensive _).holes h hi).2
    refine (sum_le_sum hn).trans ?_
    simp only [costlyOn,card_filter]
    rw [sum_comm]
  have hh := sum_le_sum (s := releasedEdges C) fun a _ => X.crossed_twelve h hi a
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hh
  rw [sum_const,smul_eq_mul] at hA hB
  have hc := released_card h C
  omega

theorem crossed_with_bonus (A B : SiteSet F) (ha : A ⊆ X.crossedSites)
    (hb : ∀ i ∈ B, C.DuoExpensive (X.entry i)) :
    3 * A.card + B.card ≤ 6 * C.release.card := by
  have hs : B ⊆ X.costlyDuos := fun i hi' => mem_filter.mpr ⟨mem_univ _,hb i hi'⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card ha)) (card_le_card hs)).trans
    (X.crossed_weighted h hi)

variable (K : C.BlockKit) (P : X.Plans) (L : C.KLabels X.shortMembers)

theorem duo_weighted_price (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i
      (187/2 + (if i ∈ X.crossedSites then 27/8 else 0) +
        (if i ∈ X.costlyDuos then 9/8 else 0)) := by
  by_cases hx : i ∈ X.costlyDuos
  · rw [ite_eq_left hx,ite_eq_left (X.costly_sub h hi hx)]
    exact X.duo_claim_mono K P _ _ (X.duo_best h hi K P L A hn) (by norm_num)
  rw [ite_eq_right hx,add_zero]
  split
  · exact X.duo_claim_mono K P _ _ (X.duo_reduced h hi K P L A hn
      (fun H => hx (mem_filter.mpr ⟨mem_univ _,H⟩))) (by norm_num)
  rename_i H
  rw [add_zero]
  exact X.duo_sparse h hi K P L A hn (fun hx => H (mem_filter.mpr ⟨mem_univ _,hx⟩))

end RegularIndex
end
end Tuza.ColorPlan
