import Tuza.DuoCheapTargets

/-! # Net cost at most 92 outside the case of one addition per list -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L.red L.spoke)

include h hi

theorem duo_remaining (A : C.ShortDuo (X.entry i) e f g r s)
    (hn : ¬C.IndependentList (X.entry i)) (hd : ¬C.DuoExpensive (X.entry i))
    (hout : i ∈ X.outsiders X.paidSitesAll) (hx : i ∉ X.matchedSites)
    (hnot : ¬ (C.fullTriangles g = ∅ ∧ (C.exteriorBases e).card = 1 ∧
      (C.exteriorBases f).card = 1 ∧ ¬ C.HasBasicSpoke e ∧ ¬ C.HasBasicSpoke f)) :
    X.NetClaim K P X.paidSitesAll (X.reserveSelected L N) (fun _ _ _ _ _ _ => False) i 92 := by
  by_cases hg : C.fullTriangles g = ∅
  case neg =>
    have hh := nonempty_iff_ne_empty.mpr hg
    refine X.contract_net K P _ _ _ (X.contract_free K P _ _ _ ?_ (fun _ _ _ _ _ => id))
    by_cases hr : r = s
    · subst s
      exact X.duo_claim_mono K P _ _ (X.duo_common_complete h hi K P _ _ A hh hn) (by norm_num)
    rcases A.different_cases h hr hh with H|H
    · exact X.duo_different_direct h hi K P _ _ A H hn
    exact X.duo_different_direct h hi K P _ _ A.swap H hn
  by_cases hc : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 2
  case neg =>
    apply X.reserve_net_sub K P _ _ L N (X.reserve_selected L N)
    refine X.contract_net K P _ _ _ (X.contract_free K P _ _ _
      (X.duo_claim_mono K P _ _ ?_ (show (365:ℝ)/4 ≤ 92 by norm_num)) (fun _ _ _ _ _ => id))
    rcases le_total (C.exteriorBases f).card (C.exteriorBases e).card with ho|ho
    · exact X.lean_rich h hi K P L A hg ho (by omega) hd
    exact X.lean_rich h hi K P L A.swap hg ho (by omega) hd
  by_cases he : C.HasBasicSpoke e → (C.exteriorBases e).card = 0
  case neg =>
    push Not at he
    apply X.reserve_net_sub K P _ _ L N (X.reserve_selected L N)
    exact X.duo_lean_mono K P _ (X.lean_probed h K P L _ A.swap hg (by omega) he.1 he.2
      (fun _ _ _ _ _ => id)) (by norm_num)
  by_cases hf : C.HasBasicSpoke f → (C.exteriorBases f).card = 0
  case neg =>
    push Not at hf
    apply X.reserve_net_sub K P _ _ L N (X.reserve_selected L N)
    exact X.duo_lean_mono K P _ (X.lean_probed h K P L _ A hg hc hf.1 hf.2
      (fun _ _ _ _ _ => id)) (by norm_num)
  by_cases ht : (C.exteriorBases e).card + (C.exteriorBases f).card ≤ 1
  · obtain ⟨_,B⟩ := A.first.basic.primary
    obtain ⟨_,H⟩ := A.second.basic.primary
    exact X.duo_lean_mono K P _ (X.duo_net_receipts h K P _ _ _ A hg ht he hf
      (fun _ _ _ _ _ => id) B H (X.join_bill K P _ _ (X.duo_any_full h K P _ _ B.basic A.left)
        (X.duo_any_full h K P _ _ H.basic A.right))) (by norm_num)
  by_cases he' : (C.exteriorBases e).card = 1
  · exact False.elim (hnot ⟨hg,he',by omega,fun H => by have := he H; omega,
      fun H => by have := hf H; omega⟩)
  refine X.contract_net K P _ _ _ (X.contract_free K P _ _ _
    (X.duo_claim_mono K P _ _ ?_ (show (169:ℝ)/2 ≤ 92 by norm_num)) (fun _ _ _ _ _ => id))
  by_cases h2 : (C.exteriorBases e).card = 2
  · exact X.duo_cheap_concentrated h hi L N hout A hx h2 K P hg (by omega)
  exact X.duo_cheap_concentrated h hi L N hout A.swap hx (by omega) K P hg (by omega)

end RegularIndex
end
end Tuza.ColorPlan
