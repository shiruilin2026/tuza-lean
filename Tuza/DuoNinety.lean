import Tuza.DuoHybridNet

/-! # A one-demand plan when one of the two lists has at most one addition -/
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


include h in
theorem ShortDuo.one_lit (K : C.BlockKit) (A : C.ShortDuo S e f g r s)
    (hg : C.fullTriangles g = ∅) (B : C.Primary f q s) (hn : ¬C.HasBasicSpoke f)
    {z : ℚ} (hz : 72 * rate (1 + (C.exteriorBases e).card) + 44 +
      (C.exteriorBases f).card * (27/4 : ℚ) + z ≤ 86) :
    K.DuoPlan S (halfRequest {f,q,s}) z := by
  obtain ⟨Z,hl,hz',hc⟩ := A.duo_head h.feasible
  have hF := all_lights A.single A.right hn
  rw [card_exteriorOptions A.single A.right] at hF
  refine BlockKit.DuoPlan.lights h.feasible A.single (A.empty_tail h K hg).home_at
    hF Z hl hz' ?_ hz
  intro σ c T t k I _ hu hs
  have ht := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact False.elim (hc K σ c T k I hu hs)
  · exact (A.swap.duo_old h.feasible I hu B).elim (fun he => .inr ⟨rfl,he⟩) Or.inl
  exact False.elim (notMem_empty _ (hg ▸ I.full))


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (L : C.KLabels X.shortMembers)

include h hi

theorem duo_no_short_growth (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (hf : (C.exteriorBases f).card = 0)
    (he : 2 ≤ (C.exteriorBases e).card) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (187/2) := by
  obtain ⟨q,B⟩ := A.second.basic.primary
  have hh := he
  rw [← card_exteriorOptions A.single A.left] at hh
  have hS : C.OnlySingles (X.entry i) f := fun _ ht => A.two_single h (option_two hh) ht
  have hn := hS.free h.feasible A.single A.right
  by_cases hm : (C.exteriorBases e).card = 2
  · exact X.duo_finish_at K P _ _ (A.one_lit h K hg B hn (z := 21/2)
      (by rw [hf,hm]; decide +kernel)) (X.duo_any_full h K P _ _ B.basic A.right) (by norm_num)
  have H : C.DuoDuty (X.entry i) {f,q,s} .large :=
    ⟨⟨f,A.right,B.basic,.inr (.inl ⟨rfl,_,_,_,_,A,by omega⟩)⟩,hS _ B.basic⟩
  have hp := (Rat.cast_le (K:=ℝ)).mpr (X.duo_discount_cap h hi H (by decide +kernel))
  refine X.duo_finish_at K P _ _ (A.one_lit h K hg B hn (z := 6) ?_)
    (X.duo_actual h hi L K P H) ?_
  · rw [hf]
    norm_num
    linarith only [duo_rate_cap (1 + (C.exteriorBases e).card)]
  push_cast at hp ⊢
  linarith only [hp]

omit hi in
theorem duo_lean_side (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (he : (C.exteriorBases e).card ≤ 1)
    (hf : (C.exteriorBases f).card ≤ 1) (hn : ¬C.HasBasicSpoke f) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (383/4) := by
  obtain ⟨q,B⟩ := A.second.basic.primary
  refine X.duo_finish_at K P _ _ (A.one_lit h K hg B hn (z := 33/4) ?_)
    (X.duo_any_full h K P _ _ B.basic A.right) (by norm_num)
  have H := duo_rate (Nat.add_le_add_left he 1)
  have hv : ((C.exteriorBases f).card : ℚ) ≤ 1 := by exact_mod_cast hf
  rw [show rate (1+1) = 3/8 by decide +kernel] at H
  linarith only [H,hv]

omit hi in
theorem duo_both_lean (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (ho : (C.exteriorBases f).card ≤ (C.exteriorBases e).card)
    (he : (C.exteriorBases e).card ≤ 1) (hn : ¬C.IndependentList (X.entry i)) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule L) i (383/4) := by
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
  have hh : (C.exteriorBases e).card = 1 := le_antisymm he (Nat.one_le_iff_ne_zero.mpr hz)
  obtain ⟨k,H⟩ := sole_exterior A.single A.left hh
  by_cases hf : C.HasBasicSpoke f
  · obtain ⟨_,B⟩ := hf
    have hu : C.OnlySingles (X.entry i) e := fun _ ht => A.only_one_spoke h ht B H
    exact X.duo_lean_side h K P L A.swap hg (ho.trans he) he (hu.free h.feasible A.single A.left)
  exact X.duo_lean_side h K P L A hg he (ho.trans he) hf

end RegularIndex
end
end Tuza.ColorPlan
