import Tuza.UnsharedRoutedPrice
import Tuza.UnsharedRib

/-! # All actual referrals are within slots, with no structural exceptions -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

include h hi
theorem referrals_in_slots (hu : i ∈ X.uSites) (H : X.GiantLong i f)
    (A : C.Giant (X.entry i) f g m a r j') (J : C.SideBase (X.entry i) f p b d t)
    (ho : t ∉ extended G F) :
    X.uBills L' N i f ⊆ C.slotContacts (X.entry i) f r d t := by
  intro T ht
  by_contra hn
  obtain ⟨S,hs,he,hO,k,Y,rfl⟩ := X.u_bill_off_slot h hi L' N (X.u_inside hu) A J ho H ht hn
  obtain ⟨_,_,B⟩ := L'.valid S (N.sub (N.eligible_sub ∅ hs))
  rw [he] at B
  have hh : r ≠ k ∧ t ≠ k := by
    constructor <;> rintro rfl <;>
      exact hn (mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp ht).1,by simp⟩))
  exact Y.no_referral h A J B.toShortSpoke hh.1 hh.2 hO

theorem referral_counts (hu : i ∈ X.uSites) (H : X.GiantLong i f) :
    let n := (X.splitsLong X.uBoundary i f).card
    let d := (X.uBills L' N i f).card
    let k := (X.enabledOrders P i f).card
    let e := (C.exteriorBases f).card
    2*e + n + d ≤ 3 ∧ 2*e + n + d + k ≤ 4 := by
  obtain ⟨g,m,r,a,j',p,b,d,t,A,J,ho,_⟩ := id H
  let B := X.uBills L' N i f
  let Y := C.slotContacts (X.entry i) f r d t
  let W := X.uList L' N i f
  have hs := X.splits_sub h hi X.uBoundary A J ho (X.u_internal h i f r t).1
  have hf : X.splitsLong X.uBoundary i f ∪ (B ∩ Y) ⊆ W ∩ Y :=
    union_subset (subset_inter ((X.sweep_internal i f).trans subset_union_left) hs)
      (inter_subset_inter_right subset_union_right)
  have hd : Disjoint (X.splitsLong X.uBoundary i f) (B ∩ Y) :=
    (X.u_disjoint h L' N i f).mono (X.sweep_internal i f) inter_subset_left
  have hh := card_le_card hf
  rw [card_union_of_disjoint hd] at hh
  have hB := card_inter_add_card_sdiff B Y
  have hW := card_inter_add_card_sdiff W Y
  have hW' : W.card = (X.splitsLong X.paidSitesAll i f).card + B.card :=
    card_union_of_disjoint (X.u_disjoint h L' N i f)
  have hx : (B \ Y).card = 0 := card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr
    (X.referrals_in_slots h hi L' N hu H A J ho))
  obtain ⟨hn,hk⟩ := X.u_total_count h hi L' N A J ho P
  unfold W B Y at *
  exact ⟨by omega,by omega⟩

theorem sweep_u_site (hu : i ∈ X.uSites)
    (hm : ∀ w s b c T, ¬ M i w s b c T)
    (hz : 371/4 ≤ z) : X.SweepClaim K P X.paidSitesAll (X.uSelected L' N) M i z := by
  obtain ⟨_,f,H⟩ := mem_filter.mp hu
  apply X.routed_giant h hi K P M L' N hu H hm
  obtain ⟨hn,hk⟩ := X.referral_counts h hi P L' N hu H
  obtain ⟨_,_,_,_,_,_,_,_,_,A,_⟩ := H
  have hh : X.routedPrice P L' N i f ≤ 88 := (u_price_bounds (A.long_options h)).2.1 hn hk
  have ht := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at ht
  linarith only [ht,hz]

omit h hi in
theorem sweep_u_sub (H : X.SweepClaim K P X.paidSitesAll (X.selectedRule L') M i z) :
    X.SweepClaim K P X.paidSitesAll (X.uSelected L' N) M i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro v w
  refine ⟨(hA v w).1,?_⟩
  intro b σ c s T e k I hd hn hh
  rcases (hA v w).2 b σ c s T e k I hd hn hh with hx|hx|hx|⟨hf,hg⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hx))
  refine .inr (.inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩))
  have hz := (hg ht).2
  by_cases hN : X.Near X.paidSitesAll i T
  · rw [ite_eq_left hN] at hz ⊢
    exact hz.imp_right fun hm hu => hm (X.u_sub L' N hu)
  rw [ite_eq_right hN] at hz ⊢
  exact hz

theorem sweep_u_joint (q : Fin (singleCount F) → ℝ) (hs : Stationary M)
    (hu : ∀ i ∈ X.uSites, (∀ w s b c T, ¬M i w s b c T) ∧ 371/4 ≤ q i)
    (ho : ∀ i ∈ X.outsiders X.paidSitesAll, i ∉ X.uSites →
      X.NetClaim K P X.paidSitesAll (X.selectedRule L') M i (q i)) :
    X.SweepJoint P K X.paidSitesAll (X.uSelected L' N) (∑ i ∈ X.outsiders X.paidSitesAll, q i) := by
  apply X.contracts_sweep P K _ _ M
  intro i hi'
  by_cases hU : i ∈ X.uSites
  · obtain ⟨hm,hq⟩ := hu i hU
    exact X.sweep_u_site h hi K P M L' N hU hm hq
  exact X.sweep_u_sub K P M L' N (X.sweep_outside h K P _ _ M hU hs (ho i hi' hU))

end
end Tuza.ColorPlan.RegularIndex
