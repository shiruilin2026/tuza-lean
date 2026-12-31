import Tuza.LocalHeadGroup

/-! # Paying for sites outside a pool with bounded local charges -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)} {L M : GroupLaw V}
variable {R Z : Edges V}

/-- Both applications of the split draw use the same sum of charges.
The heads count can be a sum even for a single site. -/
def LocalContributes (P : X.Plans) (D : Finset (Edges V)) (i : Fin (singleCount F))
    (p : ℝ) (d : ℕ) (n : ℝ) :=
  ∃ (Q : X.Orders) (B : SplitPurchase V) (u : Draw (ContactIndex V) → (V → Bool) → ℝ),
    X.totalOrders P Q + (𝔼 s, (72 * (𝔼 c, u s c) +
      44 * (𝔼 c, ((B false s c).card : ℝ)))) ≤ p ∧
    X.Accepts D i Q B ∧ ∀ s, Cut.Counts d n (B true s) (u s)

namespace LocalContributes
variable {X P}

theorem plain (H : X.LocalContributes P D i p d n) : X.Contributes P D i p := by
  obtain ⟨Q, B, u, hp, ha, hl⟩ := H
  refine ⟨_, _, le_trans ?_ hp, ha⟩
  rw [split_expectation]
  exact add_le_add le_rfl (expect_le_expect fun s _ =>
    add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ => (hl s).upper c)
      (by norm_num)) le_rfl)

theorem relax (H : X.LocalContributes P D i p d n) (hp : p ≤ q) (hd : d ≤ a) (hn : n ≤ m) :
    X.LocalContributes P D i q a m := by
  obtain ⟨Q, B, u, hb, ha, hl⟩ := H
  exact ⟨Q, B, u, hb.trans hp, ha, fun s => (hl s).relax hd hn⟩

theorem of_size {B : SplitPurchase V} {Q : X.Orders}
    (hp : X.totalOrders P Q + (Tuza.Requests.bill B : ℝ) ≤ p)
    (ha : X.Accepts D i Q B) (hl : ∀ s, Cut.Reads d (fun c => (B true s c).card)) :
    X.LocalContributes P D i p d 1 :=
  ⟨Q, B, fun s c => (B true s c).card, by rwa [← split_expectation], ha,
    fun s => Cut.Counts.of_size (hl s)⟩

theorem direct (H : X.LocalShare ∅ i p d) : X.LocalContributes P D i p d 1 := by
  obtain ⟨B, hb, ha, hl⟩ := H
  refine of_size (Q := X.noRequests) (by rw [X.no_orders, zero_add]; exact hb) ?_ hl
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨⟨j, hj, _⟩, _⟩ := ha K b σ c s T e k I hd hn hdis
  exact False.elim (notMem_empty j hj)

theorem min_price (hp : X.LocalContributes P D i p d n)
    (hq : X.LocalContributes P D i q d n) : X.LocalContributes P D i (min p q) d n := by
  rcases le_total p q with ht|ht
  · rwa [min_eq_left ht]
  rwa [min_eq_right ht]

end LocalContributes

variable (D)

theorem pool_consent_local (H : X.Eligible i) {Q : X.Orders} {r : ℚ}
    (hp : X.totalOrders P Q + r ≤ p) (ha : C.LocalConsent (X.entry i) (X.poolConsent D i Q) r d) :
    X.LocalContributes P D i p d 1 := by
  obtain ⟨B, hb, hl, hc⟩ := ha
  refine LocalContributes.of_size ((add_le_add le_rfl (Rat.cast_le.mpr hb)).trans hp)
    ?_ (fun s => (hl s).map Finset.card)
  intro K b σ c s T e k I hd hn hdis
  obtain ⟨hA, hf, hg⟩ := hc K b σ c s T e k I hn hdis
  refine ⟨hf, fun ht => ⟨H I hd hA ht, ?_⟩⟩
  split
  · rename_i hx
    simpa only [poolGate, poolType, ite_eq_right ht, ite_eq_left hx, issued, allow] using hg
  rename_i hx
  simpa only [poolGate, poolType, ite_eq_right ht, ite_eq_right hx, grants, splitRule] using hg

include h hi

theorem pool_ordinary_local (H : X.PoolPatterns D i) (E : X.Eligible i) :
    X.LocalContributes P D i 86 12 1 := by
  rcases H with ⟨T, R, A⟩|⟨T, A⟩|⟨T, R, W, Z, e, r, A, hw, hz⟩
  · obtain ⟨Q, hQ, hT, hU⟩ := X.route_pair h hi P i T R true true
    obtain ⟨_, _, _, ⟨_, _, J⟩, _⟩ := A.rules
    refine X.pool_consent_local P D E ?_ (A.local_pay (X.poolConsent D i Q) _ _ _ _ J.distinct
      (X.pool_full D Q (fun c => hT c (.inl rfl))) (X.pool_full D Q (fun c => hU c (.inl rfl))))
    rw [X.pool_fee, X.pool_fee]
    push_cast at hQ ⊢
    linarith only [hQ]
  · obtain ⟨Q, p, hq, hA⟩ := X.pool_O h hi P D A
    obtain ⟨_, _, U, W, Z, _, _, hh⟩ := A.rules
    refine X.pool_consent_local P D E hq (hA.on_list (U := {T, U, W, Z}) ?_ ?_)
    · intro K σ c R g k I _
      simpa using hh I
    have := card_insert_le T ({U, W, Z} : Finset _)
    have := card_insert_le U ({W, Z} : Finset _)
    have : ({W, Z} : Finset _).card ≤ 2 := card_le_two
    omega
  obtain ⟨Q, p, hq, hA⟩ := X.pool_M h hi P D A hw hz
  refine X.pool_consent_local P D E hq (hA.on_list (A.named h) ?_)
  have := card_insert_le T ({R, W, Z} : Finset _)
  have := card_insert_le R ({W, Z} : Finset _)
  have : ({W, Z} : Finset _).card ≤ 2 := card_le_two
  omega

theorem contribute_price_local (i : Fin (singleCount F)) :
    X.LocalContributes P D i (X.poolPrice D i) 21 1 := by
  classical
  have H : X.LocalContributes P D i (X.directPrice i) 21 1 :=
    LocalContributes.direct (X.share_lower_local h hi i)
  unfold poolPrice
  refine H.min_price ?_
  split
  · rename_i ha
    exact LocalContributes.direct ((X.overlap_local h ha).relax le_rfl (by decide))
  split
  · rename_i ha
    exact (X.pool_ordinary_local h hi P D ha.1 ha.2).relax le_rfl (by decide) le_rfl
  exact H.relax (min_le_left _ _) le_rfl le_rfl

end
end Tuza.ColorPlan.RegularIndex
