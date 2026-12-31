import Tuza.DuoCrossCount
import Tuza.DuoBest

/-! # Costs on sites that lack two distinct base contacts -/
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
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers)

include h hi

theorem duo_sparse_sorted (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card)
    (hn : ¬ C.IndependentList (X.entry i)) (hx : ¬ C.CrossedPair (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (187/2) := by
  by_cases hz : (C.exteriorBases e).card = 0
  · exfalso
    apply hn
    apply IndependentList.empty A hg
    have hf : (C.exteriorBases f).card = 0 := by omega
    intro p hp
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact no_exterior_count A.single A.left hz
    · exact no_exterior_count A.single A.right hf
    intro a ha
    exact notMem_empty a (empty_options h.feasible hg ▸ mem_exteriorOptions.mpr ha)
  by_cases he : 2 ≤ (C.exteriorBases e).card
  · by_cases hf : (C.exteriorBases f).card = 0
    · exact X.duo_no_short_growth h hi K P L A hg hf he
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (C.exteriorOptions f).card by
      rw [card_exteriorOptions A.single A.right]; omega)
    rw [← card_exteriorOptions A.single A.left] at he
    obtain ⟨m,hm,hmk⟩ := (option_two he).avoid k
    exact False.elim (hx ⟨e,A.left,f,A.right,A.ef,m,k,hm.2,(mem_exteriorOptions.mp hk).2,hmk⟩)
  have he : (C.exteriorBases e).card = 1 := by omega
  obtain ⟨k,H⟩ := sole_exterior A.single A.left he
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨q,D⟩ := A.second.basic.primary
  by_cases hf : (C.exteriorBases f).card = 0
  · by_cases hu : C.HasBasicSpoke f
    · obtain ⟨_,M⟩ := hu
      have E : C.OnlySingles (X.entry i) e := fun _ ht => A.only_one_spoke h ht M H
      exact X.duo_finish_at K P _ _ (A.swap.one_lit h K hg B (E.free h.feasible A.single A.left)
        (z := 15) (by rw [he,hf]; decide +kernel)) (X.duo_any_full h K P _ _ B.basic A.left)
        (by norm_num)
    exact X.duo_finish_at K P _ _ (A.one_lit h K hg D hu (z := 15) (by rw [he,hf]; decide +kernel))
      (X.duo_any_full h K P _ _ D.basic A.right) (by norm_num)
  have hf : (C.exteriorBases f).card = 1 := by omega
  obtain ⟨m,J⟩ := sole_exterior A.single A.right hf
  have hk : k = m := by
    by_contra hkm
    exact hx ⟨e,A.left,f,A.right,A.ef,k,m,H.2,J.2,hkm⟩
  subst m
  have E : C.OnlySingles (X.entry i) e := fun _ ht => A.shared_single h H J ht
  have U : C.OnlySingles (X.entry i) f := fun _ ht => A.swap.shared_single h J H ht
  have R := A.dual_heads (b := 57/2) h K hg E U B D (by rw [he,hf]; norm_num)
  exact X.duo_finish_at K P _ _ R (X.join_bill K P _ _
    (X.duo_any_full h K P _ _ B.basic A.left) (X.duo_any_full h K P _ _ D.basic A.right))
    (by norm_num)

theorem duo_sparse (A : C.ShortDuo (X.entry i) e f g r t)
    (hn : ¬ C.IndependentList (X.entry i)) (hx : ¬ C.CrossedPair (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (187/2) := by
  by_cases hg : C.fullTriangles g = ∅
  · rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.duo_sparse_sorted h hi K P L A hg ho hn hx
    exact X.duo_sparse_sorted h hi K P L A.swap hg ho hn hx
  have hm := nonempty_iff_ne_empty.mpr hg
  by_cases hr : r = t
  · subst t
    exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hm hn) (by norm_num)
  refine X.duo_claim_mono K P _ _ ?_ (show (92:ℝ) ≤ (187/2) by norm_num)
  rcases A.different_cases h hr hm with H|H
  · exact X.duo_different_direct h hi K P _ _ A H hn
  exact X.duo_different_direct h hi K P _ _ A.swap H hn

theorem duo_site_price (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i
      (if i ∈ X.crossedSites then 98 else 187/2) := by
  split
  · exact X.duo_best h hi K P L A hn
  rename_i H
  exact X.duo_sparse h hi K P L A hn (fun hx => H (mem_filter.mpr ⟨mem_univ _,hx⟩))

end RegularIndex
end
end Tuza.ColorPlan
