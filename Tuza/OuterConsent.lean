import Tuza.ScarceReductionOuter
import Tuza.BasicClaim
import Tuza.ScarceBasicTail

/-! # Short designations facing a dispensable basic contact

On a short list, allow a tails request whenever the partner incidence is
dispensable. On the M long list no such partner can occur, and the usual
joint draw remains available. -/

namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {T : Edges V}

namespace ScarceTable.Shared
variable {h : IsOptimal (triangles G) F} {Y : C.ScarceTable} {D : Finset (Edges V)}
    {L : C.KLabels D} {M : ShortGrouping D L.red L.spoke} {pre : Finset (Edges V)}
    {I : C.RegularIndex} {P : I.Plans} {Q : C.scarceSites → Finset (Sym2 V)} {K : C.BlockKit}
    {B : Y.Shared h L M pre I P Q K}

theorem BasicTail.claim (H : B.BasicTail)
    {J : Type*} [Fintype J] (A : C.TicketSheet (J ⊕ B.batch.lights)) (U : A.Reserve)
    (X : Order V → C.MarkBuy) (π : Order V) {b : Bool} {σ : C.B → Fin 3} {c : V → Bool}
    (hh : C.BasicClaim b T) (hn : ¬ K.secured b σ c T) :
    ¬Disjoint T (B.batch.shared h A U X π b σ c) := by
  obtain ⟨rfl,i,_,_,I,hb⟩ := hh
  exact H.hit A U X π σ c i I hb hn

end ScarceTable.Shared

namespace RegularIndex
open Tuza.Requests
open Tuza.Credits (Permission)
variable (X : C.RegularIndex) {i j : Fin (singleCount F)}
    {e f r k g t : Sym2 V} {S U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

def BasicOpposite (i : Fin (singleCount F)) (T : Edges V) (j : Fin (singleCount F)) :=
  j ∈ X.outsideSites ∧ j ≠ i ∧ C.Dispensable (X.entry j) T ∧
    ∃ f k, C.Incidence (X.entry j) T f k ∧ C.BasicKey f k

def ScarceOpposite (i : Fin (singleCount F)) :=
  ∀ ⦃T e k⦄, C.Incidence (X.entry i) T e k → ¬C.Dispensable (X.entry i) T →
    ∀ ⦃j⦄, X.BasicOpposite i T j → X.entry j ∈ C.scarceSites

def outerType (i : Fin (singleCount F)) (T : Edges V) : Permission :=
  if X.ToRegular i T then .paid
  else if X.Near D i T ∨ X.FacingDisp i T then .tails else .mutual

def outerGate (i : Fin (singleCount F)) (T : Edges V) : Gate (ContactIndex V) :=
  issued (X.outerType D i T) (X.splitSide i T) T

def outerConsent (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => (X.fulfills i T Q b ∧ X.outerGate D i T b s) ∧ OpenTriad G F T

def outerJoint (i : Fin (singleCount F)) (Q : X.Orders)
    (w : JointDraw V) : Consent (ContactIndex V) V :=
  fun T b s => X.outerConsent D i Q T b s ∨
    (X.fulfills i T Q b ∧ ¬ X.FacingDisp i T ∧ b = true ∧ X.jointGate D L i T w b s)

def OuterBill (i : Fin (singleCount F)) (p : ℝ) :=
  ∃ (Q : X.Orders) (B : JointDraw V → SplitPurchase V),
    X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (B w)) : ℝ) ≤ p ∧
    ∀ w (K : C.BlockKit) b σ c s T e k, C.Incidence (X.entry i) T e k →
      ¬K.secured b σ c T → Disjoint T (B w b s c) →
      SinglePartner F (X.entry i) T ∧ X.outerJoint D L i Q w T b s

theorem outer_fee (i : Fin (singleCount F)) (T : Edges V) :
    (X.outerType D i T).fee = X.designationFee i T true := by
  unfold outerType designationFee
  split_ifs <;> norm_num [Permission.fee]
  contradiction

theorem outer_gain (i : Fin (singleCount F)) (T : Edges V) :
    11/2 ≤ units (X.outerGate D i T)/8 - X.designationFee i T true := by
  rw [outerGate,units_issue,← X.outer_fee D]
  linarith only [Credits.single_gain (X.outerType D i T)]

theorem outer_full (Q : X.Orders) (E : OpenTriad G F T) (H : ∀ b, X.fulfills i T Q b) :
    X.outerConsent D i Q T = issued (X.outerType D i T) (X.splitSide i T) T := by
  funext b s
  exact propext ((and_iff_left E).trans (and_iff_right (H b)))

theorem outer_short {q : ℝ} {Q : X.Orders} {p : ℚ}
    (H : X.totalOrders P Q + p ≤ q)
    (A : C.WithConsent (X.entry i) (X.outerConsent D i Q) p) :
    X.OuterBill P D L i q := by
  obtain ⟨B,hb,hc⟩ := A
  refine ⟨Q,fun _ => B,?_,?_⟩
  · rw [Fintype.expect_const]
    exact (add_le_add le_rfl (Rat.cast_le.mpr hb)).trans H
  intro w K b σ c s T e k I hn hs
  exact (hc K b σ c s T e k I hn hs).imp_right Or.inl

include h

theorem basic_opposite (I : C.Incidence (X.entry i) T e k) (E : OpenTriad G F T)
    (hd : X.FacingDisp i T) : ∃ j, X.BasicOpposite i T j := by
  obtain ⟨j,hj,hji,hm,hD⟩ := hd
  have hp : SinglePartner F (X.entry i) T :=
    ⟨_,X.entry_single j,fun he => hji (X.entry.injective he),hm⟩
  obtain ⟨l,hl,f,r,W,he,J⟩ := X.opposite_site h I hp
  obtain rfl := X.other_unique h I (X.incident_meets J) hl hm hji
  subst T
  have hr : r ∉ extended G F := by
    obtain ⟨a,ha,hn⟩ := E
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.first W.left)))
    · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub W.second W.right)))
    exact hn
  obtain rfl := C.tag_exterior hr (I.key_of_red h.feasible (by simp : r ∈ _) W.red)
  exact ⟨_,hj,hji,hD,f,_,J,hr,e,C.single_nonbase h.feasible W.first W.left,W.swap.triad⟩


theorem outer_obligation {Q : X.Orders} {b : Bool} {s : Draw (ContactIndex V)} {w : JointDraw V}
    (I : C.Incidence (X.entry i) T e k) (hp : SinglePartner F (X.entry i) T)
    (hg : X.outerJoint D L i Q w T b s) :
    (b = false ∧ ∃ j, X.BasicOpposite i T j) ∨
      (X.fulfills i T Q b ∧ (¬X.ToRegular i T → X.AdjacentSite i T X.outsideSites ∧
        if X.Near D i T then b = false ∨ ¬ X.Delegates D (L w) i T else X.grants i T b s)) := by
  rcases hg with ⟨⟨hf,hg⟩,he⟩|⟨hf,he,rfl,hg⟩
  · by_cases ht : X.ToRegular i T
    · exact .inr ⟨hf,fun hn => False.elim (hn ht)⟩
    by_cases hd : X.FacingDisp i T
    · exact .inl ⟨by simpa [outerGate,outerType,ht,hd,issued,allow] using hg,
        X.basic_opposite h I he hd⟩
    refine .inr ⟨hf,fun _ => ⟨(X.adjacent_iff h I hp ht).mpr hd,?_⟩⟩
    split
    · rename_i hm
      exact .inl (by simpa [outerGate,outerType,ht,hm,issued,allow] using hg)
    rename_i hm
    simpa [outerGate,outerType,ht,hd,hm,grants,splitRule] using hg
  refine .inr ⟨hf,fun ht => ⟨(X.adjacent_iff h I hp ht).mpr he,?_⟩⟩
  split
  · rename_i hm
    exact .inr (by simpa [jointGate,ht,hm,selectHead] using hg)
  rename_i hm
  simpa [jointGate,ht,hm,permit,issuedType,grants,splitRule] using hg

theorem outer_mark {p : ℝ} (A : X.OuterBill P D L i p) (hr : X.ScarceOpposite i) :
    X.MarkClaim K P D L i p := by
  obtain ⟨Q,B,hq,hB⟩ := A
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => Q,fun w s b _ c => B w b s c,?_,?_,?_⟩
  · simp only [TicketSite.nil_fee,Rat.cast_zero,add_zero,mark_splits,expect_add_distrib,
      Fintype.expect_const]
    simpa [Fintype.expect_eq_sum_div_card] using hq
  · intro w b σ c s T e k I hd hn hh
    obtain ⟨hp,hg⟩ := hB w K b σ c s T e k I hn hh
    rcases X.outer_obligation h D L I hp hg with ⟨rfl,j,J⟩|H
    · exact .inl ⟨rfl,⟨_,hr I hd J⟩,J.2.2.2⟩
    exact .inr (.inr H)
  exact fun j => False.elim (notMem_empty _ j.property)

end RegularIndex
end
end Tuza.ColorPlan
