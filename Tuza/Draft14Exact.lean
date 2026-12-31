import Tuza.Draft22Roster

/-! # §§14 and 19. Exact branches for ordinary designations

Fix the short or long designation before sampling any bits. In particular,
the opposite end of a long M designation can be asked to pay on its
assigned half of heads only. The long demand is protected locally on tails.
-/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open Tuza.Credits (Permission bit)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (P : X.Plans)
    (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {S T R W Z : Edges V} {e f r k : Sym2 V}

def eligibleLong (i : Fin (singleCount F)) (T : Edges V) :=
  ¬ isP X i ∧ ∃ e, C.AtM (X.entry i) e ∧ T ∈ C.basicTriangles e

def validLong (long : Fin (singleCount F) → Edges V → Prop) :=
  ∀ i T, long i T → eligibleLong X i T

def branch (long : Fin (singleCount F) → Edges V → Prop)
    (i : Fin (singleCount F)) (T : Edges V) (b : Bool) (s : Coin V) : Prop :=
  if long i T then b = true ∧ splitRule (X.splitSide i) T b s else b = false

def ExactBoundary (long : Fin (singleCount F) → Edges V → Prop)
    (Q : X.Orders) (Y : Coin V → C.MarkBuy) : Prop :=
  ∀ s (K : C.BlockKit) b σ c, ∀ i ∈ D, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ K.secured b σ c T → Disjoint T (Y s b σ c) →
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
    (OpenTriad G F T ∧ ∃ j ∈ X.outsideSites, j ∉ D ∧ j ≠ i ∧
      (∃ f, C.Incidence (X.entry j) T f k) ∧ branch X long i T b s)

namespace Exact
variable (U : Supply F) {Q : X.Orders} {L : Edges V → Prop}
    {b : Bool} {s : Coin V}

/-- Choose one of the two ordinary permissions for each contact. -/
def selected (i : Fin (singleCount F)) (L : Edges V → Prop)
    (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.fulfills i T Q b ∧ OpenTriad G F T ∧
    if L T then ¬ isP X i ∧ (∃ e, C.AtM (X.entry i) e ∧ T ∈ C.basicTriangles e) ∧
      b = true ∧ longGate X D U i T b s
    else short X D i T b s

theorem ordinary_consent (H : selected X D U i L Q T b s) :
    consent X D U i Q T b s := by
  refine ⟨H.1,H.2.1,?_⟩
  have hh := H.2.2
  split at hh
  · exact .inr hh
  exact .inl hh

include h in
theorem outside (I : C.Incidence (X.entry i) T e k)
    (hj : j ∉ D) (hn : j ≠ i) (hm : ¬Disjoint T (X.entry j))
    (nr : ¬ X.ToRegular i T) (H : selected X D U i L Q T b s) :
    if L T then b = true ∧ U i T b s else b = false := by
  have he (p : Prop) : ¬ beside X D i T p := by
    rintro ⟨l,hl,hn',hm',_⟩
    exact hj ((X.other_unique h I hm' hn' hm hn) ▸ hl)
  have hh := H.2.2
  split at hh
  · rename_i ht
    rw [ite_eq_left ht]
    exact ⟨hh.2.2.1,by simpa [longGate,nr,he] using hh.2.2.2⟩
  rename_i ht
  simpa [ht,short,shortType,nr,he,issued,allow] using hh

theorem as_short (ho : OpenTriad G F T) (hf : ∀ b, X.fulfills i T Q b) :
    selected X D U i (fun _ => False) Q T = short X D i T := by
  funext b s
  simp [selected,ho,hf]

theorem as_long (hp : ¬isP X i) (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e)
    (hl : L T) (hf : X.fulfills i T Q true) (s : Coin V)
    (hs : longGate X D U i T true s) : selected X D U i L Q T true s := by
  refine ⟨hf,open_basic ht,?_⟩
  rw [ite_eq_left hl]
  exact ⟨hp,⟨e,A,ht⟩,rfl,hs⟩

def SelectedRow (i : Fin (singleCount F)) : Prop :=
  ∃ (L : Edges V → Prop) (Q : X.Orders) (p : ℚ), X.totalOrders P Q + p ≤ 86 ∧
    C.LocalConsent (X.entry i) (selected X D U i L Q) p 12

include h in
theorem overlapping (H : C.Overlapping (X.entry i)) : SelectedRow X P D U i := by
  obtain ⟨e,f,r,H⟩ := H
  obtain ⟨a,p,k,A⟩ := two_entries H.single H.left H.two H.first
  obtain ⟨d,q,l,B⟩ := two_entries H.single H.right H.two' H.second
  have hs : C.WithConsent (X.entry i) (selected X D U i (fun _ => False) X.noRequests) (667/8) := by
    refine ⟨fun _ _ => commonBuy e a p f d q r,?_,?_⟩
    · simp only [Tuza.Requests.bill,Tuza.Requests.price,Fintype.expect_const]
      exact A.price h B H.single H.left H.right H.diff
    intro K b σ c s T g m I hn hd
    apply False.elim
    refine (A.cover B ?_ hn) hd
    rcases H.only I with rfl|rfl
    · exact .inl ⟨I.2.2.2.1,H.fixed I⟩
    exact .inr ⟨I.2.2.2.1,H.fixed' I⟩
  refine ⟨_,X.noRequests,_,by rw [X.no_orders]; norm_num,
    hs.on_list (U := C.basicTriangles e ∪ C.basicTriangles f) ?_ ?_⟩
  · intro K σ c T g m I _
    rcases H.only I with rfl|rfl
    · exact mem_union_left _ (H.fixed I)
    exact mem_union_right _ (H.fixed' I)
  have h₁ : (C.basicTriangles e).card = 2 := H.two
  have h₂ : (C.basicTriangles f).card = 2 := H.two'
  have := card_union_le (C.basicTriangles e) (C.basicTriangles f)
  omega

include h hi in
theorem patternP (hp : isP X i) : SelectedRow X P D U i := by
  obtain ⟨Q,p,hp',hc⟩ := payP X h hi P D U hp
  have heq : selected X D U i (fun _ => False) Q = consent X D U i Q := by
    funext T b s
    simp [selected,consent,hp]
  exact ⟨_,Q,p,hp',heq.symm ▸ hc⟩

include h hi in
theorem patternO (A : C.PatternO (X.entry i) T) (ht : OpenTriad G F T) :
    SelectedRow X P D U i := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hg : 11/2 ≤ units (selected X D U i (fun _ => False) Q T)/8 -
      X.designationFee i T true := by
    rw [as_short X D U ht (fun b => hT b (.inl rfl))]
    exact short_gain X D i T
  refine ⟨_,Q,_,?_,A.local_pay _ hg⟩
  push_cast
  linarith only [hQ]

include h in
/-- A short designation, if it names the same contact as the long
designation, takes precedence. In that case the long permission is
never needed in the proof of protection. -/
theorem one_long (M : C.PatternM S T R W Z e r) (A : Consent (ContactIndex V) V)
    (a b : Gate (ContactIndex V)) (u v : ℚ)
    (hA : ∀ b s, a b s → SinglePartner F S T ∧ A T b s)
    (hB : W ≠ T → ∀ s, b true s → A W true s)
    (gain : 13/2 ≤ (units a + units (onHeads b) +
        units (onHeads (noneAllowed (ContactIndex V))))/8 - u - v - 0) :
    C.WithConsent S A (86 - u - v - 0) := by
  obtain ⟨X,Y,H⟩ := M.short
  obtain ⟨L,N,J⟩ := M.long
  let d := noneAllowed (ContactIndex V)
  refine ⟨fun coin s c => cancelPair a d X Y r coin s c ∪ longPair b d L N e coin s c,
    by linarith only [H.rates.class_M J.rates M.edge gain r],?_⟩
  intro K coin σ c s B g k E hn hd
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp hd
  have hp := H.protects a d K coin σ c s
  by_cases he : B = T
  · subst B
    exact hA _ _ (hp.1 hn hl)
  rcases (M.paid E).resolve_left he with rfl|rfl
  · exact False.elim (hp.2 hn hl)
  obtain ⟨hc,ht⟩ := disjoint_union_right.mp hr
  cases coin
  · exact False.elim (disjoint_left.mp ht E.demand_mem (mem_buy ⟨rfl,(E.unpaid hn).1⟩))
  have hR := no_base_head h M.base E hn
  rw [M.lists,mem_insert,mem_singleton] at hR
  have hj := J.protects (includeTails b) (includeTails d) K true σ c s
  rcases hR with rfl|rfl
  · exact ⟨M.designation.1,hB he s ((hj.1 hn hc).resolve_left (by decide))⟩
  exact False.elim ((hj.2 hn hc).resolve_left (by decide))

include h hi in
theorem patternM (hu : Sufficient X D U) (hd : i ∈ D) (hp : ¬isP X i)
    (M : C.PatternM (X.entry i) T R W Z e r) (A : C.AtM (X.entry i) e)
    (ht : OpenTriad G F T) : SelectedRow X P D U i := by
  let N := noneAllowed (ContactIndex V)
  have hw : W ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hz : Z ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hn : ({T,R,W,Z} : Finset _).card * 3 ≤ 12 := by
    have := card_insert_le T ({R,W,Z} : Finset _)
    have := card_insert_le R ({W,Z} : Finset _)
    have : ({W,Z} : Finset _).card ≤ 2 := card_le_two
    omega
  rcases M.designation.2 with hZ|hT
  · obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    have hg : 13/2 ≤ (units N + units (onHeads (longGate X D U i W)) +
        units (onHeads (longGate X D U i Z)))/8 - 0 - X.designationFee i W false -
        X.designationFee i Z false := by
      rw [show units N = 0 from units_none]
      linarith only [long_gain X D U hu hd hp A hw,long_gain X D U hu hd hp A hz]
    let L : Edges V → Prop := fun B => B = W ∨ B = Z
    have hr := M.pay h (selected X D U i L Q) N _ _ _ _ _
      (fun _ _ h => False.elim h)
      (as_long X D U hp A hw (L := L) (.inl rfl) (hW true (.inr rfl)))
      (fun s h => ⟨hZ,as_long X D U hp A hz (L := L) (.inr rfl) (hZ' true (.inr rfl)) s h⟩) hg
    refine ⟨L,Q,_,?_,hr.on_list (M.named h) hn⟩
    push_cast at hQ ⊢
    linarith only [hQ]
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  have hg : 13/2 ≤ (units (short X D i T) + units (onHeads (longGate X D U i W)) +
      units (onHeads N))/8 - X.designationFee i T true - X.designationFee i W false - 0 := by
    linarith only [short_gain X D i T,long_gain X D U hu hd hp A hw,units_nonneg (onHeads N)]
  let L : Edges V → Prop := fun B => B = W ∧ B ≠ T
  have hr := one_long h M (selected X D U i L Q) _ _ _ _
    (fun b _ hh => ⟨hT,hT' b (.inl rfl),ht,by simpa [L] using hh⟩)
    (fun hne => as_long X D U hp A hw (L := L) ⟨rfl,hne⟩ (hW true (.inr rfl))) hg
  refine ⟨L,Q,_,?_,hr.on_list (M.named h) hn⟩
  push_cast at hQ ⊢
  linarith only [hQ]

include h hi in
theorem row (hu : Sufficient X D U) (hd : i ∈ D) (A : classOf X i) :
    SelectedRow X P D U i := by
  rcases A with A|A
  · exact overlapping X h P D U A
  by_cases hp : isP X i
  · exact patternP X h hi P D U hp
  rcases A with A|⟨_,B,ho⟩|⟨_,_,_,_,_,_,M,B,ho⟩
  · exact (hp A).elim
  · exact patternO X h hi P D U B ho
  exact patternM X h hi P D U hu hd hp M B ho

end Exact

include h hi in
theorem exact_joint (ho : D ⊆ X.outsideSites) (hd : ∀ i ∈ D, classOf X i) :
    ∃ (long : Fin (singleCount F) → Edges V → Prop)
      (Q : X.Orders) (Y : Coin V → C.MarkBuy) (u : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 12 D.card) ∧
      (𝔼 s, C.tallyWeight (u s)) + X.totalOrders P Q ≤ 86 * D.card ∧
      ExactBoundary X D long Q Y ∧ validLong X long := by
  let U : Supply F := fun i T => splitRule (X.splitSide i) T
  have hh (i : D) : Exact.SelectedRow X P D U i :=
    Exact.row X h hi P D U (enough X D) i.property (hd i i.property)
  unfold Exact.SelectedRow LocalConsent at hh
  choose L Q p hp Y hy hl hc using hh
  let long (i : Fin (singleCount F)) : Edges V → Prop :=
    if h : i ∈ D then fun T => L ⟨i,h⟩ T ∧ eligibleLong X i T else fun _ => False
  let Z (s : Coin V) (i : D) : C.MarkBuy := fun b _ c => Y i b s c
  let u (s : Coin V) (i : D) : C.MarkTally := fun b _ c => (Y i b s c).card
  refine ⟨long,X.combineOrders Q,fun s => MarkBuy.pack (Z s),
    fun s b σ c => ∑ i, u s i b σ c,?_,?_,?_⟩
  · intro s
    have hb (i : D) : C.MarkBound (Z s i) (u s i) 12 1 :=
      MarkBound.exact_size fun _ => (hl i s).map Finset.card
    simpa using MarkBound.pack hb
  · have he (i : D) : (𝔼 s, C.tallyWeight (u s i)) + X.totalOrders P (Q i) ≤ 86 := by
      have hv : (𝔼 s, C.tallyWeight (u s i)) = (Tuza.Requests.bill (Y i) : ℝ) := by
        simp only [u,tallyWeight,Fintype.expect_const,split_expectation]
      rw [hv,add_comm]
      exact (add_le_add le_rfl (Rat.cast_le.mpr (hy i))).trans (hp i)
    have hs := sum_le_sum (s := univ) fun i _ => he i
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hs
    simp only [C.tally_sum,expect_sum_comm]
    linarith only [hs,X.combineOrders_price P Q]
  constructor
  case right =>
    intro i T H
    unfold long at H
    split at H
    · exact H.2
    contradiction
  intro s K b σ c i hi' T e k I hn hm
  have miss (j : D) : Disjoint T (Y j b s c) :=
    hm.mono_right (subset_biUnion_of_mem (fun j => Z s j b σ c) (mem_univ j))
  obtain ⟨ht,ha⟩ := hc ⟨i,hi'⟩ K b σ c s T e k I hn (miss _)
  by_cases nr : X.ToRegular i T
  · exact .inl ⟨nr,X.fulfill_lift (B := Q) ⟨i,hi'⟩ ha.1⟩
  obtain ⟨j,hj,hne,f,r,_,_,J⟩ := X.opposite_outside h I ht nr
  have hout : j ∉ D := by
    intro hj'
    have hx := (hc ⟨j,hj'⟩ K b σ c s T f k J hn (miss _)).2
    exact no_pass_back X h D U ho hi' hj' hne I J
      (Exact.ordinary_consent X D U ha) (Exact.ordinary_consent X D U hx)
  refine .inr ⟨ha.2.1,j,hj,hout,hne,⟨f,J⟩,?_⟩
  have hh := Exact.outside X h D U I hout hne (X.incident_meets J) nr ha
  by_cases hl : L ⟨i,hi'⟩ T
  · have hg := ha.2.2
    rw [ite_eq_left hl] at hg
    have hx : eligibleLong X i T := ⟨hg.1,hg.2.1⟩
    simpa [branch,long,hi',hl,hx,U] using hh
  simpa [branch,long,hi',hl] using hh

end
end Tuza.ColorPlan.RegularIndex.Draft14
