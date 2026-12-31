import Tuza.UnsharedJoint
import Tuza.UnsharedConsent

/-! # Delegations on the true paid sites while synchronizing every other outside grant -/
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

def sweepRouted (w : JointDraw V) : GroupLaw V :=
  fun S e f r => S ∈ X.paidSitesAll ∧ L w S e f r

theorem route_iff :
    X.Delegates X.uBoundary (X.sweepRouted L w) i T ↔ X.Delegates X.paidSitesAll (L w) i T := by
  constructor
  · rintro ⟨S,_,e,f,t,H,hT,hS,hL⟩
    exact ⟨S,hS,e,f,t,H,hT,hL⟩
  rintro ⟨S,hS,e,f,t,H,hT,hL⟩
  exact ⟨S,X.u_near hS,e,f,t,H,hT,hS,hL⟩

theorem sweep_internal (i : Fin (singleCount F)) (f : Sym2 V) :
    X.splitsLong X.uBoundary i f ⊆ X.splitsLong X.paidSitesAll i f := by
  intro T ht
  obtain ⟨ht,hr,hn,hd⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨ht,hr,?_,hd⟩
  rintro ⟨j,hj,hD,hh⟩
  exact hn ⟨j,hj,X.u_near hD,hh⟩

include h hi
theorem sweep_counts (hu : i ∈ X.uSites) (H : X.GiantLong i f) :
    let n := (X.splitsLong X.uBoundary i f).card
    let d := (X.uBills L' N i f).card
    let k := (X.enabledOrders P i f).card
    let e := (C.exteriorBases f).card
    2*e + n + d ≤ 4 ∧ 2*e + n + d + k ≤ 5 := by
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
  have hx : (B \ Y).card ≤ 1 := X.u_original_one h hi L' N (X.u_inside hu) A J ho H
  obtain ⟨hn,hk⟩ := X.u_total_count h hi L' N A J ho P
  unfold W B Y at *
  exact ⟨by omega,by omega⟩

theorem sweep_credit (hu : i ∈ X.uSites) (H : X.GiantLong i f) :
    let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
    36 * halfPow (C.exteriorBases f).card * uFloor (X.uBills L' N i f).card *
      (3/4)^(X.splitsLong X.uBoundary i f).card ≤
      36 * X.savingLong X.uBoundary (X.sweepRouted (X.uSelected L' N)) Q i f true := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  let Y := X.sweepRouted (X.uSelected L' N)
  have hf : f ∈ X.entry i := by
    obtain ⟨_,_,_,_,_,_,_,_,_,E,_⟩ := H
    exact E.first
  have hh (w : JointDraw V) :
      X.reservedLong X.uBoundary Y Q i f w true ⊆ X.uDrawn L' N i f w := by
    intro T ht
    obtain ⟨ht,hd,⟨_,hn⟩|⟨hn,_,hw⟩⟩ := mem_filter.mp ht
    · exact False.elim (hn (X.long_fulfills h hf ht))
    have hb := (X.route_iff _).mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hd,hn,w,hb⟩,hb⟩
  have hb := X.u_discount h hi L' N (X.u_inside hu) H
  have hx := hb.trans (expect_le_expect (s := univ) fun w _ =>
    Credits.halfPow_anti (card_le_card (hh w)))
  have hx' := (mul_le_mul_of_nonneg_left hx (Credits.halfPow_nonneg
    (extraLong C f true).card)).trans (X.reserved_floor _ _ Q i f true)
  have he : extraLong C f true = C.exteriorBases f := rfl
  rw [he] at hx'
  have hc := (mul_le_mul_of_nonneg_right hx' (by positivity)).trans
    (X.savings_bound h _ _ Q i f true)
  rw [mul_assoc (36:ℚ) (halfPow _),mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

end
end Tuza.ColorPlan.RegularIndex
