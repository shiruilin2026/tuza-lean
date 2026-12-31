import Tuza.Draft14Exact

/-! # §§14, 19. Ordinary designations before the priority and page draws

Choose the long M contacts first. Their opposite ends may then select
the available heads permissions using the common auxiliary draw.
Coverage holds pointwise, while the charges are averaged over the draw.
-/
namespace Tuza.ColorPlan.RegularIndex.Draft14
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (P : X.Plans)
    (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {S T R W Z : Edges V} {e f r k : Sym2 V}
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def assigned (_X : C.RegularIndex) (long : Fin (singleCount F) → Edges V → Prop)
    (U : Supply F) (i : Fin (singleCount F)) (T : Edges V) (b : Bool) (s : Coin V) : Prop :=
  if long i T then b = true ∧ U i T b s else b = false

def AssignedBoundary (long : Fin (singleCount F) → Edges V → Prop)
    (U : Supply F) (Q : X.Orders) (Y : Coin V → C.MarkBuy) : Prop :=
  ∀ s (K : C.BlockKit) b σ c, ∀ i ∈ D, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ K.secured b σ c T → Disjoint T (Y s b σ c) →
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
    (OpenTriad G F T ∧ ∃ j ∈ X.outsideSites, j ∉ D ∧ j ≠ i ∧
      (∃ f, C.Incidence (X.entry j) T f k) ∧ assigned X long U i T b s)

namespace Exact

def MeanSelected (U : Ω → Supply F) (i : Fin (singleCount F)) (L : Edges V → Prop) :=
  ∃ (Q : Ω → X.Orders) (p : Ω → ℚ),
    (𝔼 w, (X.totalOrders P (Q w) + (p w : ℝ))) ≤ 86 ∧
    ∀ w, C.LocalConsent (X.entry i) (selected X D (U w) i L (Q w)) (p w) 12

/-- I, P and O work without any external long permissions. For a
regular or internal contact the short rule already admits each of the
remaining possibilities. -/
theorem no_long (U : Supply F) {Q : X.Orders} {L : Edges V → Prop}
    {b : Bool} {s : Coin V} (H : selected X D
      (fun _ _ => noneAllowed (ContactIndex V)) i L Q T b s) :
    selected X D U i (fun _ => False) Q T b s := by
  refine ⟨H.1,H.2.1,?_⟩
  simp only [ite_false]
  have hh := H.2.2
  split at hh
  case isFalse => exact hh
  obtain ⟨hp,_,rfl,ha⟩ := hh
  by_cases hr : X.ToRegular i T
  · simp [short,shortType,hr,issued,allow]
  by_cases hb : beside X D i T True
  · simp [short,hr,hp,hb]
  by_cases hn : beside X D i T False
  · simpa [short,shortType,longGate,hr,hb,hp,hn,splitRule] using ha
  simp [longGate,hr,hb,hn,noneAllowed] at ha

theorem short_mean (U : Ω → Supply F)
    (H : SelectedRow X P D (fun _ _ => noneAllowed (ContactIndex V)) i) :
    MeanSelected X P D U i (fun _ => False) := by
  obtain ⟨L,Q,p,hp,Y,hy,hl,hc⟩ := H
  refine ⟨fun _ => Q, fun _ => p, by simpa using hp,?_⟩
  intro w
  refine ⟨Y,hy,hl,?_⟩
  intro K b σ c s T e k I hn hd
  exact (hc K b σ c s T e k I hn hd).imp_right (no_long X D (U w))

include h in
/-- The one-long calculation, with the short designation taking
precedence if the named contacts coincide. -/
theorem one_long_mean (M : C.PatternM S T R W Z e r)
    (H : Ω → Consent (ContactIndex V) V) (A B : Ω → Gate (ContactIndex V))
    {α β : ℚ} (hp : SinglePartner F S T)
    (ha : ∀ w b s, A w b s → H w T b s)
    (hb : W ≠ T → ∀ w s, B w true s → H w W true s)
    (hA : 11/2 ≤ (𝔼 w, units (A w))/8 - α) (hB : HeadSaving B β) :
    ∃ Y : Ω → SplitPurchase V,
      (𝔼 w, Tuza.Requests.bill (Y w)) + α + β ≤ 86 ∧
      ∀ w (K : C.BlockKit) coin σ c s T e k, C.Incidence S T e k → ¬ K.secured coin σ c T →
        Disjoint T (Y w coin s c) → SinglePartner F S T ∧ H w T coin s := by
  let g (w : Ω) := (units (A w) + units (onHeads (B w)))/8 - 13/2
  have facts (w) := one_long h M (H w) (A w) (B w) (g w) 0
    (fun b s h => ⟨hp,ha w b s h⟩) (fun hn => hb hn w)
    (by unfold g; linarith only [units_nonneg (onHeads (noneAllowed (ContactIndex V)))])
  unfold WithConsent at facts
  choose Y hY hy using facts
  refine ⟨Y,?_,hy⟩
  have hh := expect_le_expect (s := univ) fun w _ => hY w
  simp only [g,expect_sub_distrib,expect_add_distrib,div_eq_mul_inv,← expect_mul,
    Fintype.expect_const] at hh
  unfold HeadSaving at hB
  linarith only [hh,hA,hB]

include h hi in
theorem choose_m (hd : i ∈ D) (hp : ¬isP X i)
    (M : C.PatternM (X.entry i) T R W Z e r) (A : C.AtM (X.entry i) e)
    (ht : OpenTriad G F T) :
    ∃ L : Edges V → Prop, (∀ B, L B → eligibleLong X i B) ∧
      ∀ U : Ω → Supply F, MeanSupply X D U → MeanSelected X P D U i L := by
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
        SinglePartner F (X.entry i) T ∧ selected X D (U w) i L Q T coin s)
      (hh : X.totalOrders P Q + ((𝔼 w, Tuza.Requests.bill (Y w)) : ℚ) ≤ 86) :
      MeanSelected X P D U i L := by
    refine ⟨fun _ => Q,fun w => Tuza.Requests.bill (Y w),?_,?_⟩
    · rw [expect_add_distrib,Fintype.expect_const]
      simpa only [Fintype.expect_eq_sum_div_card,Rat.cast_div,Rat.cast_sum,
        Rat.cast_natCast] using hh
    intro w
    have hy : C.WithConsent (X.entry i) (selected X D (U w) i L Q)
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
    obtain ⟨Y,hy,hc⟩ := M.two_long h (fun w => selected X D (U w) i L Q)
      (fun w => longGate X D (U w) i W) (fun w => longGate X D (U w) i Z) hZ
      (fun w => as_long X D (U w) hp A hw (L := L) (.inl rfl) (hW true (.inr rfl)))
      (fun w => as_long X D (U w) hp A hz (L := L) (.inr rfl) (hZ' true (.inr rfl)))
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
  obtain ⟨Y,hy,hc⟩ := one_long_mean h M (fun w => selected X D (U w) i L Q)
    (fun _ => short X D i T) (fun w => longGate X D (U w) i W)
    (α := X.designationFee i T true) hT
    (fun _ b _ hh => ⟨hT' b (.inl rfl),ht,by simpa [L] using hh⟩)
    (fun hn w => as_long X D (U w) hp A hw (L := L) ⟨rfl,hn⟩ (hW true (.inr rfl)))
    (by rw [Fintype.expect_const]; exact short_gain X D i T) (saved X D U hu hd hp A hw)
  apply make U L Q Y hc
  have hh := Rat.cast_le (K := ℝ) |>.mpr hy
  push_cast at hQ hh ⊢
  linarith only [hQ,hh]

include h hi in
theorem choose_row (hd : i ∈ D) (A : classOf X i) :
    ∃ L : Edges V → Prop, (∀ B, L B → eligibleLong X i B) ∧
      ∀ U : Ω → Supply F, MeanSupply X D U → MeanSelected X P D U i L := by
  let U₀ : Supply F := fun _ _ => noneAllowed (ContactIndex V)
  have regular (H : SelectedRow X P D U₀ i) :
      ∃ L : Edges V → Prop, (∀ B, L B → eligibleLong X i B) ∧
        ∀ U : Ω → Supply F, MeanSupply X D U → MeanSelected X P D U i L :=
    ⟨fun _ => False,fun _ h => h.elim,fun U _ => short_mean X P D U H⟩
  rcases A with A|A
  · exact regular (overlapping X h P D U₀ A)
  by_cases hp : isP X i
  · exact regular (patternP X h hi P D U₀ hp)
  rcases A with A|⟨_,B,ho⟩|⟨_,_,_,_,_,_,M,B,ho⟩
  · exact (hp A).elim
  · exact regular (patternO X h hi P D U₀ B ho)
  exact choose_m X h hi P D hd hp M B ho

end Exact

include h hi in
/-- The family can name its long requests before the supplied rules are
chosen. Each later rule needs to furnish its share on average only. -/
theorem exact_average_select (ho : D ⊆ X.outsideSites) (hd : ∀ i ∈ D, classOf X i) :
    ∃ long, validLong X long ∧
      ∀ U : Ω → Supply F, MeanSupply X D U →
      ∃ (Q : Ω → X.Orders) (Y : Ω → Coin V → C.MarkBuy) (u : Ω → Coin V → C.MarkTally),
        (∀ w s, C.MarkBound (Y w s) (u w s) 12 D.card) ∧
        (𝔼 w, ((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w))) ≤ 86 * D.card ∧
        ∀ w, AssignedBoundary X D long (U w) (Q w) (Y w) := by
  choose L helig hrow using fun i : D =>
    Exact.choose_row (Ω := Ω) X h hi P D i.property (hd i i.property)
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
  unfold Exact.MeanSelected LocalConsent at hh
  choose Q p hp Y hy hl hc using hh
  let q (w : Ω) := ∑ i, (X.totalOrders P (Q i w) + (p i w : ℝ))
  have ha : (𝔼 w, q w) ≤ 86 * D.card := by
    unfold q
    rw [expect_sum_comm]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  suffices (∀ w, ∃ (R : X.Orders) (B : Coin V → C.MarkBuy) (v : Coin V → C.MarkTally),
      (∀ s, C.MarkBound (B s) (v s) 12 D.card) ∧
      (𝔼 s, C.tallyWeight (v s)) + X.totalOrders P R ≤ q w ∧
      AssignedBoundary X D long (U w) R B) by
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
      (Exact.ordinary_consent X D (U w) ha) (Exact.ordinary_consent X D (U w) hx)
  refine .inr ⟨ha.2.1,j,hj,hout,hne,⟨f,J⟩,?_⟩
  simpa only [assigned,long,dite_eq_left hi'] using
    Exact.outside X h D (U w) I hout hne (X.incident_meets J) nr ha

include h hi in
theorem exact_average (U : Ω → Supply F) (hu : MeanSupply X D U)
    (ho : D ⊆ X.outsideSites) (hd : ∀ i ∈ D, classOf X i) :
    ∃ (long : Fin (singleCount F) → Edges V → Prop)
      (Q : Ω → X.Orders) (Y : Ω → Coin V → C.MarkBuy) (u : Ω → Coin V → C.MarkTally),
      (∀ w s, C.MarkBound (Y w s) (u w s) 12 D.card) ∧
      (𝔼 w, ((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w))) ≤ 86 * D.card ∧
      (∀ w, AssignedBoundary X D long (U w) (Q w) (Y w)) ∧ validLong X long := by
  obtain ⟨long,hl,H⟩ := exact_average_select (Ω := Ω) X h hi P D ho hd
  obtain ⟨Q,Y,u,hy,hp,hc⟩ := H U hu
  exact ⟨long,Q,Y,u,hy,hp,hc,hl⟩

end
end Tuza.ColorPlan.RegularIndex.Draft14

