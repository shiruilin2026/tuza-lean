import Tuza.Draft19Matched
import Tuza.Draft14ExactMean

/-! # Sections 17 and 22. Protection after all substitutions

Use the ordinary purchases already constructed in §14. The remaining
buyers work with one common set of edges. The duty at a contact facing
an ordinary buyer follows its actual short or long designation. A
neighbor whose purchase has already been made may retain responsibility.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (long : Fin (singleCount F) → Edges V → Prop) (U : Supply F)

def mixed := team X ∪ late X

include h hi in
theorem mixed_eq : mixed X = X.unsettled \ early X := by
  ext i
  have ht : i ∈ team X → i ∈ X.unsettled := fun hm => team_sub X h hi hm
  simp only [mixed,late,early,rest,mem_union,mem_sdiff]
  tauto

def required (s : Coin V) (j : Fin (singleCount F)) (T : Edges V) (b : Bool) :=
  (¬ C.Dispensable (X.entry j) T ∧
    ¬∃ i ∈ X.outsideSites, i ∉ mixed X ∧ i ≠ j ∧
      ∃ e k, C.Incidence (X.entry i) T e k) ∨
  (OpenTriad G F T ∧ ∃ i ∈ early X, i ≠ j ∧ ¬ Disjoint T (X.entry i) ∧ assigned X long U i T b s)

def protects (s : Coin V) (R : X.Orders) (B : C.MarkBuy) :=
  ∀ b σ c, ∀ j ∈ mixed X, ∀ T f k, C.Incidence (X.entry j) T f k →
    required X long U s j T b → ¬K.secured b σ c T → Disjoint T (B b σ c) →
    X.ToRegular j T ∧ X.fulfills j T R b

variable {Q R : X.Orders} {Y : Coin V → C.MarkBuy} {A B : C.MarkBuy} {s : Coin V}
include h hi in
theorem mixed_routes (hd : AssignedBoundary X (early X) long U Q Y)
    (ha : ∀ b σ c, ∀ i ∈ X.further, i ∉ X.unsettled →
        ∀ T e k, C.Incidence (X.entry i) T e k → ¬K.secured b σ c T → ¬Disjoint T (A b σ c))
    (hb : protects X K long U s R B) :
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
      rcases hd s K b σ c j hjd T f r J hn hY with hr|⟨hop,_,_,_,_,_,ht⟩
      · exact (X.no_partner_regular h J (X.further_outside hf) hne.symm (X.incident_meets I) hr.1).elim
      have hp := hb b σ c i hj' T e k I
        (.inr ⟨hop,j,hjd,hne,X.incident_meets J,ht⟩) hn hB
      exact (X.no_partner_regular h I hj hne (X.incident_meets J) hp.1).elim
    exact .inr ⟨hu,j,hj,hne.symm,hu',fun d => hu' (disp_unsettled X h hi J d),f,r,J⟩
  have hp : required X long U s i T b := .inl ⟨hI,hx⟩
  obtain ⟨ht,hr⟩ := hb b σ c i hj' T e k I hp hn hB
  exact .inl ⟨ht,X.fulfill_lift (B := fun b : Bool => if b then Q else R) false hr⟩

/-- The prices of the actual purchases. For §22 alone there is no
term count or bound on the number of bits used by a purchase. -/
def price :=
  ∀ long, validLong X long →
    ∃ U : JointDraw V → Supply F, MeanSupply X (early X) U ∧
    ∃ (R : JointDraw V → Coin V → X.Orders) (B : JointDraw V → Coin V → C.MarkBuy),
      (∀ w s, protects X K long (U w) s (R w s) (B w s)) ∧
      (𝔼 w, 𝔼 s, ((markBill (C := C) (B w s) : ℝ) + X.totalOrders P (R w s))) ≤
        86 * (team X).card + 86 * (late X).card + 14 * C.release.card

/-- A single tally of the final union suffices, including after a switch. -/
def counted (d : ℕ) (p : ℝ) :=
  ∀ long, validLong X long →
    ∃ U : JointDraw V → Supply F, MeanSupply X (early X) U ∧
    ∃ (R : JointDraw V → Coin V → X.Orders) (B : JointDraw V → Coin V → C.MarkBuy)
      (u : JointDraw V → Coin V → C.MarkTally),
      (∀ w s, protects X K long (U w) s (R w s) (B w s)) ∧
      (∀ w s, C.MarkBound (B w s) (u w s) d (p * packingNumber G)) ∧
      (𝔼 w, 𝔼 s, (C.tallyWeight (u w s) + X.totalOrders P (R w s))) ≤
        86 * (team X).card + 86 * (late X).card + 14 * C.release.card

theorem counted.price_of {d : ℕ} {p : ℝ} (hc : counted X K P d p) : price X K P := by
  intro long hl
  obtain ⟨W,hw,R,B,u,ha,hb,hp⟩ := hc long hl
  refine ⟨W,hw,R,B,ha,le_trans ?_ hp⟩
  exact expect_le_expect fun w _ => expect_le_expect fun s _ =>
    add_le_add (C.tally_bound _ _ (hb w s)) le_rfl

/-- For one graph we may read every bit. This observation supplies
no absolute constant for the savings in §23. -/
theorem price.counted_of (hn : 0 < packingNumber G) (hp : price X K P) :
    counted X K P (Fintype.card V) 1 := by
  intro long hl
  obtain ⟨W,hw,R,B,ha,hb⟩ := hp long hl
  refine ⟨W,hw,R,B,fun w s b σ c => (B w s b σ c).card,ha,?_,?_⟩
  · intro w s
    have hn' : (1:ℝ) ≤ 1 * packingNumber G := by rw [one_mul]; exact_mod_cast hn
    refine (MarkBound.exact_size (C := C) (A := B w s) ?_).relax le_rfl hn'
    intro σ
    refine ⟨univ,by simp,?_⟩
    intro c c' he
    rw [show c = c' from funext (fun v => he v (mem_univ _))]
  simpa only [tally_exact] using hb

include h hi in
theorem mixed_paid {d : ℕ} {p : ℝ} (H : counted X K P d p) :
    ∃ A : X.Balanced K P,
      Cut.IntegerBill (max 17 d) ((6+p) * packingNumber G)
        (fun x => A.rule.count true (Cut.color x)) := by
  obtain ⟨long,hg,Hlong⟩ := exact_average_select (Ω := JointDraw V) X h hi P (early X)
    (fun _ ht => early_sub X ht) (fun _ ht => (mem_filter.mp (mem_sdiff.mp ht).1).2)
  obtain ⟨W,hw,R,B,z,hb,hz,hp⟩ := H long hg
  obtain ⟨Q,Y,u,hy,hq,hd⟩ := Hlong W hw
  obtain ⟨A,a,ha,hac,han⟩ := retained X h hi K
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
  have ht := finish X h hi K P (mixed_routes X h hi K long (W w) (hd w) han (hb w s))
    (((ha.union (hy w s)).union (hz w s)).relax le_rfl he) (by
      rw [tally_add,tally_add]
      linarith only [hs,sum_budget X h hi,hac,merge_cost X P (Q w) (R w s)])
  rw [← max_assoc, show max 17 (max 4 12) = 17 by decide,
    show (5:ℝ)+(1+p) = 6+p by ring] at ht
  exact ht

end Draft14
end
end Tuza.ColorPlan.RegularIndex
