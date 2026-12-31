import Tuza.Direct15PairRule

/-! # Section 14. Ordinary sites with the additional Section 17 P pairs
The long M choices and the regular orders are unchanged. The modified
short permission only acts at a contact opposite a Section 17 P pair. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15.Pair
open Finset Sym2 FullCut Tuza.Requests Draft14
open Tuza.Credits (Permission bit)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (P : X.Plans)
    (D B : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {S T R W Z : Edges V} {e f r k : Sym2 V} {b : Bool} {s : Coin V}
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]



def Boundary (long : Fin (singleCount F) → Edges V → Prop)
    (U : Supply F) (Q : X.Orders) (Y : Coin V → C.MarkBuy) : Prop :=
  ∀ s (K : C.BlockKit) b σ c, ∀ i ∈ D, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ K.secured b σ c T → Disjoint T (Y s b σ c) →
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
    (OpenTriad G F T ∧ ∃ j ∈ X.outsideSites, j ∉ D ∧ j ≠ i ∧
      (∃ f, C.Incidence (X.entry j) T f k) ∧ release X B long U i j T b s)

def selected (U : Supply F) (i : Fin (singleCount F)) (L : Edges V → Prop)
    (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.fulfills i T Q b ∧ OpenTriad G F T ∧
    if L T then ¬ isP X i ∧ (∃ e, C.AtM (X.entry i) e ∧ T ∈ C.basicTriangles e) ∧
      b = true ∧ longGate X D U i T b s
    else shortRule X D B i T b s

include h in
theorem internal (U : Supply F) {Q : X.Orders} {L : Edges V → Prop}
    (I : C.Incidence (X.entry i) T e k)
    (hj : j ∉ B) (hn : j ≠ i) (hm : ¬Disjoint T (X.entry j))
    (H : selected X D B U i L Q T b s) : consent X D U i Q T b s := by
  refine Exact.ordinary_consent X D U (L := L) ?_
  have he : ¬near X B i T := by rwa [near_iff X h B I hn hm]
  simpa only [selected,Exact.selected,shortRule,he,false_and,↓reduceIte] using H

include h in
theorem external (U : Supply F) {Q : X.Orders} {L : Edges V → Prop}
    (I : C.Incidence (X.entry i) T e k)
    (hj : j ∉ D) (hn : j ≠ i) (hm : ¬Disjoint T (X.entry j))
    (nr : ¬ X.ToRegular i T) (H : selected X D B U i L Q T b s) :
    if L T then b = true ∧ U i T b s else if j ∈ B then
      if isP X i then issued .mutual (X.splitSide i T) T b s else b = true
    else b = false := by
  have he (p : Prop) : ¬ beside X D i T p := by
    rintro ⟨l,hl,hn',hm',_⟩
    exact hj ((X.other_unique h I hm' hn' hm hn) ▸ hl)
  have hh := H.2.2
  split at hh
  · rename_i ht
    rw [ite_eq_left ht]
    exact ⟨hh.2.2.1,by simpa [longGate,nr,he] using hh.2.2.2⟩
  rename_i ht
  rw [ite_eq_right ht]
  by_cases hp : j ∈ B
  · by_cases hi : isP X i <;> simpa [shortRule,near_iff X h B I hn hm,hp,nr,hi] using hh
  simpa [shortRule,near_iff X h B I hn hm,hp,short,shortType,nr,he,issued,allow] using hh

theorem as_long (U : Supply F) {Q : X.Orders} {L : Edges V → Prop}
    (hp : ¬isP X i) (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e)
    (hl : L T) (hf : X.fulfills i T Q true) (s : Coin V)
    (hs : longGate X D U i T true s) : selected X D B U i L Q T true s := by
  refine ⟨hf,open_basic ht,?_⟩
  rw [ite_eq_left hl]
  exact ⟨hp,⟨e,A,ht⟩,rfl,hs⟩

def MeanSelected (U : Ω → Supply F) (i : Fin (singleCount F)) (L : Edges V → Prop) :=
  ∃ (Q : Ω → X.Orders) (p : Ω → ℚ),
    (𝔼 w, (X.totalOrders P (Q w) + (p w : ℝ))) ≤ 86 ∧
    ∀ w, C.LocalConsent (X.entry i) (selected X D B (U w) i L (Q w)) (p w) 12

def basicConsent (i : Fin (singleCount F)) (Q : X.Orders) : Consent (ContactIndex V) V :=
  fun T b s => X.fulfills i T Q b ∧ OpenTriad G F T ∧ shortRule X D B i T b s

def Static (i : Fin (singleCount F)) :=
  ∃ (Q : X.Orders) (p : ℚ), X.totalOrders P Q + p ≤ 86 ∧
    C.LocalConsent (X.entry i) (basicConsent X D B i Q) p 12

theorem as_short (Q : X.Orders) (ho : OpenTriad G F T) (hf : ∀ b, X.fulfills i T Q b) :
    basicConsent X D B i Q T = shortRule X D B i T := by
  funext b s
  simp [basicConsent,ho,hf]

theorem static_mean (U : Ω → Supply F) (H : Static X P D B i) :
    MeanSelected X P D B U i (fun _ => False) := by
  obtain ⟨Q,p,hp,hc⟩ := H
  refine ⟨fun _ => Q,fun _ => p,by simpa using hp,fun w => ?_⟩
  have he : selected X D B (U w) i (fun _ => False) Q = basicConsent X D B i Q := by
    funext T b s
    simp [selected,basicConsent]
  rw [he]
  exact hc

include h in
theorem overlapping (H : C.Overlapping (X.entry i)) : Static X P D B i := by
  obtain ⟨e,f,r,H⟩ := H
  obtain ⟨a,p,k,A⟩ := two_entries H.single H.left H.two H.first
  obtain ⟨d,q,l,B'⟩ := two_entries H.single H.right H.two' H.second
  have hs : C.WithConsent (X.entry i) (basicConsent X D B i X.noRequests) (667/8) := by
    refine ⟨fun _ _ => commonBuy e a p f d q r,?_,?_⟩
    · simp only [Tuza.Requests.bill,Tuza.Requests.price,Fintype.expect_const]
      exact A.price h B' H.single H.left H.right H.diff
    intro K b σ c s T g m I hn hd
    apply False.elim
    refine (A.cover B' ?_ hn) hd
    rcases H.only I with rfl|rfl
    · exact .inl ⟨I.2.2.2.1,H.fixed I⟩
    exact .inr ⟨I.2.2.2.1,H.fixed' I⟩
  refine ⟨X.noRequests,_,by rw [X.no_orders]; norm_num,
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
theorem patternP (hp : isP X i) : Static X P D B i := by
  obtain ⟨T,R,A,ht,hr⟩ := id hp
  obtain ⟨Q,hQ,hT,hR⟩ := X.route_pair h hi P i T R true true
  obtain ⟨_,_,_,⟨_,_,J⟩,_⟩ := A.rules
  have he {W} (ho : OpenTriad G F W) (hf : ∀ b, X.fulfills i W Q b) :
      basicConsent X D B i Q W =
        issued (kind X D B i W) (X.splitSide i W) W :=
    (as_short X D B Q ho hf).trans (p_gate X D B hp)
  refine ⟨Q,_,?_,A.local_pay _ _ _ _ _ J.distinct
    (he ht fun c => hT c (.inl rfl))
    (he hr fun c => hR c (.inl rfl))⟩
  rw [fee_eq,fee_eq]
  push_cast at hQ ⊢
  linarith only [hQ]

include h hi in
theorem patternO (A : C.PatternO (X.entry i) T) (ht : OpenTriad G F T) :
    Static X P D B i := by
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  have hg : 11/2 ≤ units (basicConsent X D B i Q T)/8 - X.designationFee i T true := by
    rw [as_short X D B Q ht (fun b => hT b (.inl rfl))]
    exact gain X D B i T
  refine ⟨Q,_,?_,A.local_pay _ hg⟩
  push_cast
  linarith only [hQ]
include h hi in
theorem choose_m (hd : i ∈ D) (hp : ¬isP X i)
    (M : C.PatternM (X.entry i) T R W Z e r) (A : C.AtM (X.entry i) e)
    (ht : OpenTriad G F T) :
    ∃ L : Edges V → Prop, (∀ B, L B → eligibleLong X i B) ∧
      ∀ U : Ω → Supply F, MeanSupply X D U → MeanSelected X P D B U i L := by
  have hw : W ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hz : Z ∈ C.basicTriangles e := by rw [M.lists]; simp
  have hn : ({T,R,W,Z} : Finset _).card * 3 ≤ 12 := by
    have := card_insert_le T ({R,W,Z} : Finset _)
    have := card_insert_le R ({W,Z} : Finset _)
    have : ({W,Z} : Finset _).card ≤ 2 := card_le_two
    omega
  have make (U : Ω → Supply F) (L : Edges V → Prop) (Q : X.Orders) (Y : Ω → SplitPurchase V)
      (hc : ∀ w (K : C.BlockKit) coin σ c s T e k, C.Incidence (X.entry i) T e k →
        ¬ K.secured coin σ c T → Disjoint T (Y w coin s c) →
        SinglePartner F (X.entry i) T ∧ selected X D B (U w) i L Q T coin s)
      (hh : X.totalOrders P Q + ((𝔼 w, Tuza.Requests.bill (Y w)) : ℚ) ≤ 86) :
      MeanSelected X P D B U i L := by
    refine ⟨fun _ => Q,fun w => Tuza.Requests.bill (Y w),?_,?_⟩
    · rw [expect_add_distrib,Fintype.expect_const]
      simpa only [Fintype.expect_eq_sum_div_card,Rat.cast_div,Rat.cast_sum,
        Rat.cast_natCast] using hh
    intro w
    have hy : C.WithConsent (X.entry i) (selected X D B (U w) i L Q)
        (Tuza.Requests.bill (Y w)) := ⟨_,le_rfl,hc w⟩
    exact hy.on_list (M.named h) hn
  rcases M.designation.2 with hZ|hT
  · let L : Edges V → Prop := fun B => B = W ∨ B = Z
    refine ⟨L,?_,?_⟩
    · rintro _ (rfl|rfl)
      · exact ⟨hp,e,A,hw⟩
      exact ⟨hp,e,A,hz⟩
    intro U hu
    obtain ⟨Q,hQ,hW,hZ'⟩ := X.route_pair h hi P i W Z false false
    obtain ⟨Y,hy,hc⟩ := M.two_long h (fun w => selected X D B (U w) i L Q)
      (fun w => longGate X D (U w) i W) (fun w => longGate X D (U w) i Z) hZ
      (fun w => as_long X D B (U w) hp A hw (L := L) (.inl rfl) (hW true (.inr rfl)))
      (fun w => as_long X D B (U w) hp A hz (L := L) (.inr rfl) (hZ' true (.inr rfl)))
      (saved X D U hu hd hp A hw) (saved X D U hu hd hp A hz)
    apply make U L Q Y hc
    have hh := Rat.cast_le (K := ℝ) |>.mpr hy
    push_cast at hQ hh ⊢
    linarith only [hQ,hh]
  let L : Edges V → Prop := fun B => B = W ∧ B ≠ T
  refine ⟨L,?_,?_⟩
  · rintro _ ⟨rfl,_⟩
    exact ⟨hp,e,A,hw⟩
  intro U hu
  obtain ⟨Q,hQ,hT',hW⟩ := X.route_pair h hi P i T W true false
  obtain ⟨Y,hy,hc⟩ := Exact.one_long_mean h M (fun w => selected X D B (U w) i L Q)
    (fun _ => shortRule X D B i T) (fun w => longGate X D (U w) i W)
    (α := X.designationFee i T true) hT
    (fun _ b _ hh => ⟨hT' b (.inl rfl),ht,by simpa [L] using hh⟩)
    (fun hn w => as_long X D B (U w) hp A hw (L := L) ⟨rfl,hn⟩ (hW true (.inr rfl)))
    (by rw [Fintype.expect_const]; exact gain X D B i T) (saved X D U hu hd hp A hw)
  apply make U L Q Y hc
  have hh := Rat.cast_le (K := ℝ) |>.mpr hy
  push_cast at hQ hh ⊢
  linarith only [hQ,hh]

include h hi in
theorem choose_row (hd : i ∈ D) (A : classOf X i) :
    ∃ L : Edges V → Prop, (∀ B, L B → eligibleLong X i B) ∧
      ∀ U : Ω → Supply F, MeanSupply X D U → MeanSelected X P D B U i L := by
  have regular (H : Static X P D B i) :
      ∃ L : Edges V → Prop, (∀ B, L B → eligibleLong X i B) ∧
        ∀ U : Ω → Supply F, MeanSupply X D U → MeanSelected X P D B U i L :=
    ⟨fun _ => False,fun _ h => h.elim,fun U _ => static_mean X P D B U H⟩
  rcases A with A|A
  · exact regular (overlapping X h P D B A)
  by_cases hp : isP X i
  · exact regular (patternP X h hi P D B hp)
  rcases A with A|⟨_,A',ho⟩|⟨_,_,_,_,_,_,M,A',ho⟩
  · exact (hp A).elim
  · exact regular (patternO X h hi P D B A' ho)
  exact choose_m X h hi P D B hd hp M A' ho

include h hi in
/-- The family can name its long requests before the supplied rules are
chosen. Each later rule needs to furnish its share on average only. -/
theorem select (hsep : Disjoint D B) (ho : D ⊆ X.outsideSites) (hd : ∀ i ∈ D, classOf X i) :
    ∃ long, validLong X long ∧
      ∀ U : Ω → Supply F, MeanSupply X D U →
      ∃ (Q : Ω → X.Orders) (Y : Ω → Coin V → C.MarkBuy) (u : Ω → Coin V → C.MarkTally),
        (∀ w s, C.MarkBound (Y w s) (u w s) 12 D.card) ∧
        (𝔼 w, ((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w))) ≤ 86 * D.card ∧
        ∀ w, Boundary X D B long (U w) (Q w) (Y w) := by
  choose L helig hrow using fun i : D =>
    choose_row (Ω := Ω) X h hi P D B i.property (hd i i.property)
  let long (i : Fin (singleCount F)) : Edges V → Prop :=
    if h : i ∈ D then L ⟨i,h⟩ else fun _ => False
  refine ⟨long,?_,?_⟩
  · intro i T hT
    unfold long at hT
    split at hT
    · exact helig _ T hT
    contradiction
  intro U hu
  have hh (i : D) := hrow i U hu
  unfold MeanSelected LocalConsent at hh
  choose Q p hp Y hy hl hc using hh
  let q (w : Ω) := ∑ i, (X.totalOrders P (Q i w) + (p i w : ℝ))
  have ha : (𝔼 w, q w) ≤ 86 * D.card := by
    unfold q
    rw [expect_sum_comm]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  suffices (∀ w, ∃ (R : X.Orders) (Z' : Coin V → C.MarkBuy) (v : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (Z' s) (v s) 12 D.card) ∧
      (𝔼 s, C.tallyWeight (v s)) + X.totalOrders P R ≤ q w ∧
      Boundary X D B long (U w) R Z') by
    choose R B v hv ht hd using this
    exact ⟨R,B,v,hv,(expect_le_expect fun w _ => ht w).trans ha,hd⟩
  intro w
  let R (i : D) := Q i w
  unfold q
  let Z (s : Coin V) (i : D) : C.MarkBuy := fun b _ c => Y i w b s c
  let u (s : Coin V) (i : D) : C.MarkTally := fun b _ c => (Y i w b s c).card
  refine ⟨X.combineOrders R,fun s => MarkBuy.pack (Z s),
    fun s b σ c => ∑ i, u s i b σ c,?_,?_,?_⟩
  · intro s
    have hb (i : D) : C.MarkBound (Z s i) (u s i) 12 1 :=
      MarkBound.exact_size fun _ => (hl i w s).map Finset.card
    simpa using MarkBound.pack hb
  · have he (i : D) : (𝔼 s, C.tallyWeight (u s i)) ≤ (p i w : ℝ) := by
      simp only [u,tallyWeight,Fintype.expect_const,←split_expectation]
      exact Rat.cast_le.mpr (hy i w)
    have hs := sum_le_sum (s := univ) fun i _ => he i
    simp only [C.tally_sum,expect_sum_comm,sum_add_distrib]
    linarith only [hs,X.combineOrders_price P R]
  intro s K b σ c i hi' T e k I hn hm
  have miss (j : D) : Disjoint T (Y j w b s c) :=
    hm.mono_right (subset_biUnion_of_mem (fun j => Z s j b σ c) (mem_univ j))
  obtain ⟨ht,ha⟩ := hc ⟨i,hi'⟩ w K b σ c s T e k I hn (miss _)
  by_cases nr : X.ToRegular i T
  · exact .inl ⟨nr,X.fulfill_lift (B := R) ⟨i,hi'⟩ ha.1⟩
  obtain ⟨j,hj,hne,f,r,_,_,J⟩ := X.opposite_outside h I ht nr
  have hout : j ∉ D := by
    intro hj'
    have hx := (hc ⟨j,hj'⟩ w K b σ c s T f k J hn (miss _)).2
    exact no_pass_back X h D (U w) ho hi' hj' hne I J
      (internal X h D B (U w) I (disjoint_left.mp hsep hj') hne (X.incident_meets J) ha) (internal X h D B (U w) J (disjoint_left.mp hsep hi') hne.symm (X.incident_meets I) hx)
  refine .inr ⟨ha.2.1,j,hj,hout,hne,⟨f,J⟩,?_⟩
  simpa only [release,long,dite_eq_left hi'] using
    external X h D B (U w) I hout hne (X.incident_meets J) nr ha

end
end Tuza.ColorPlan.RegularIndex.Direct15.Pair
