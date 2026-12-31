import Tuza.Direct15Compatible

/-! # §§14, 17, 22. The final draw with late P pairs
The only change to the ordinary boundary is that a P contact names
the opposite index when passing its permission to the later rows. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15.Pair
open Finset Sym2 FullCut Tuza.Requests Draft14
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans) (E : Finset (Fin (singleCount F)))
    (long : Fin (singleCount F) → Edges V → Prop) (U : Supply F)

def requiredP (s : Coin V) (j : Fin (singleCount F)) (T : Edges V) (b : Bool) :=
  (¬ C.Dispensable (X.entry j) T ∧
    ¬∃ i ∈ X.outsideSites, i ∉ mixed X ∧ i ≠ j ∧
      ∃ e k, C.Incidence (X.entry i) T e k) ∨
  (OpenTriad G F T ∧ ∃ i ∈ early X, i ≠ j ∧ ¬ Disjoint T (X.entry i) ∧ release X E long U i j T b s)

def protectsP (s : Coin V) (R : X.Orders) (B : C.MarkBuy) :=
  ∀ b σ c, ∀ j ∈ mixed X, ∀ T f k, C.Incidence (X.entry j) T f k →
    requiredP X E long U s j T b → ¬K.secured b σ c T → Disjoint T (B b σ c) →
    X.ToRegular j T ∧ X.fulfills j T R b

variable {Q R : X.Orders} {Y : Coin V → C.MarkBuy} {A B : C.MarkBuy} {s : Coin V}
include h hi in
theorem mixed_routes (hd : Boundary X (early X) E long U Q Y)
    (ha : ∀ b σ c, ∀ i ∈ X.further, i ∉ X.unsettled →
        ∀ T e k, C.Incidence (X.entry i) T e k → ¬K.secured b σ c T → ¬Disjoint T (A b σ c))
    (hb : protectsP X K E long U s R B) :
    X.Complementary22 K (merge X Q R)
      (fun b σ c => A b σ c ∪ Y s b σ c ∪ B b σ c) (fun i _ _ => i ∈ X.unsettled) := by
  have ho : early X ⊆ X.outsideSites := fun _ ht => early_sub X ht
  intro b σ c i hf T e k I hI hn hmiss
  obtain ⟨hAY,hB⟩ := disjoint_union_right.mp hmiss
  obtain ⟨hA,hY⟩ := disjoint_union_right.mp hAY
  have hu : i ∈ X.unsettled :=
    by_contra fun hm => ha b σ c i hf hm T e k I hn hA
  by_cases hd' : i ∈ early X
  · rcases hd s K b σ c i hd' T e k I hn hY with
      hr|⟨hop,j,hj,hout,hne,⟨f,J⟩,ht⟩
    · exact .inl ⟨hr.1,X.fulfill_lift (B := fun b : Bool => if b then Q else R) true hr.2⟩
    by_cases hj' : j ∈ X.unsettled
    · have hp := hb b σ c j ((mixed_eq X h hi).symm ▸ mem_sdiff.mpr ⟨hj',hout⟩) T f k J
        (.inr ⟨hop,i,hd',hne.symm,X.incident_meets I,ht⟩) hn hB
      exact (X.no_partner_regular h J (ho hd') hne.symm (X.incident_meets I) hp.1).elim
    exact .inr ⟨hu,j,hj,hne.symm,hj',fun he => hj' (disp_unsettled X h hi J he),f,k,J⟩
  have hj' : i ∈ mixed X := by rw [mixed_eq X h hi]; exact mem_sdiff.mpr ⟨hu,hd'⟩
  by_cases hx : ∃ j ∈ X.outsideSites, j ∉ mixed X ∧ j ≠ i ∧ ∃ f r, C.Incidence (X.entry j) T f r
  · obtain ⟨j,hj,hout,hne,f,r,J⟩ := hx
    by_cases hu' : j ∈ X.unsettled
    · rw [mixed_eq X h hi] at hout
      have hjd : j ∈ early X := by_contra fun hh => hout (mem_sdiff.mpr ⟨hu',hh⟩)
      rcases hd s K b σ c j hjd T f r J hn hY with hr|⟨hop,l,_,_,hl,⟨_,W⟩,ht⟩
      · exact (X.no_partner_regular h J (X.further_outside hf) hne.symm (X.incident_meets I) hr.1).elim
      have he := X.other_unique h J (X.incident_meets W) hl (X.incident_meets I) hne.symm
      subst l
      have hp := hb b σ c i hj' T e k I
        (.inr ⟨hop,j,hjd,hne,X.incident_meets J,ht⟩) hn hB
      exact (X.no_partner_regular h I hj hne (X.incident_meets J) hp.1).elim
    exact .inr ⟨hu,j,hj,hne.symm,hu',fun d => hu' (disp_unsettled X h hi J d),f,r,J⟩
  have hp : requiredP X E long U s i T b := .inl ⟨hI,hx⟩
  obtain ⟨ht,hr⟩ := hb b σ c i hj' T e k I hp hn hB
  exact .inl ⟨ht,X.fulfill_lift (B := fun b : Bool => if b then Q else R) false hr⟩

def countedP (d : ℕ) (p : ℝ) :=
  ∀ long, validLong X long →
    ∃ U : JointDraw V → Supply F, MeanSupply X (early X) U ∧
    ∃ (R : JointDraw V → Coin V → X.Orders) (B : JointDraw V → Coin V → C.MarkBuy)
      (u : JointDraw V → Coin V → C.MarkTally),
      (∀ w s, protectsP X K E long (U w) s (R w s) (B w s)) ∧
      (∀ w s, C.MarkBound (B w s) (u w s) d (p * packingNumber G)) ∧
      (𝔼 w, 𝔼 s, (C.tallyWeight (u w s) + X.totalOrders P (R w s))) ≤
        86 * (team X).card + 86 * (late X).card + 14 * C.release.card

include h hi in
theorem mixed_paid (hE : E ⊆ late X) {d : ℕ} {p : ℝ} (H : countedP X K P E d p) :
    ∃ A : X.Balanced K P,
      Cut.IntegerBill (max 17 d) ((6+p) * packingNumber G)
        (fun x => A.rule.count true (Cut.color x)) := by
  have hsep : Disjoint (early X) E := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp (mem_sdiff.mp (hE h₂)).1).2 (mem_sdiff.mp h₁).1
  obtain ⟨long,hg,Hlong⟩ := select (Ω := JointDraw V) X h hi P (early X) E hsep
    (fun _ ht => early_sub X ht) (fun _ ht => (mem_filter.mp (mem_sdiff.mp ht).1).2)
  obtain ⟨W,hw,R,B,z,hb,hz,hp⟩ := H long hg
  obtain ⟨Q,Y,u,hy,hq,hd⟩ := Hlong W hw
  obtain ⟨A,a,ha,hac,han⟩ := Draft14.retained X h hi K
  have hx : (𝔼 w, (((𝔼 s, C.tallyWeight (u w s)) + X.totalOrders P (Q w)) +
      (𝔼 s, (C.tallyWeight (z w s) + X.totalOrders P (R w s))))) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card := by
    rw [expect_add_distrib]
    linarith only [hp,hq]
  obtain ⟨w,_,hw'⟩ := exists_le_of_expect_le univ_nonempty hx
  have hx' : (𝔼 s, (C.tallyWeight (u w s) +
      (C.tallyWeight (z w s) + X.totalOrders P (R w s)))) ≤
      86 * (early X).card + 86 * (team X).card + 86 * (late X).card + 14 * C.release.card -
        X.totalOrders P (Q w) := by
    rw [expect_add_distrib]
    linarith only [hw']
  obtain ⟨s,_,hs⟩ := exists_le_of_expect_le univ_nonempty hx'
  have he : ((X.further \ X.unsettled).card : ℝ) + (early X).card + p * packingNumber G ≤
      (1 + p) * packingNumber G := by
    rw [add_mul,one_mul]
    exact add_le_add (first_terms X h) le_rfl
  have ht := Draft14.finish X h hi K P (mixed_routes X h hi K E long (W w) (hd w) han (hb w s))
    (((ha.union (hy w s)).union (hz w s)).relax le_rfl he) (by
      rw [tally_add,tally_add]
      linarith only [hs,sum_budget X h hi,hac,merge_cost X P (Q w) (R w s)])
  rw [← max_assoc, show max 17 (max 4 12) = 17 by decide,
    show (5:ℝ)+(1+p) = 6+p by ring] at ht
  exact ht

end
end Tuza.ColorPlan.RegularIndex.Direct15.Pair

