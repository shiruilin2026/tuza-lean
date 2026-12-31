import Tuza.LateGroups
import Tuza.LatentSelection

/-! # The short-request ledger and the regular comparison (§19)

Fix the independent permission draws after the local costs have been
combined. The resulting deterministic rule works for every coloring and
uses the same regular requests, permutations and block matchings. -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit)
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f r : Sym2 V} {a u x y : V}

/-- The price of an individual designation on heads and its complement. -/
theorem split_cost (ht : {e, f, r} ∈ triangles G) (i : I) (n : ℕ) (hn : n ≤ 72) :
    let P := Policy.portion n hn
    charge (take P i (act e f)) = (n : ℚ) / 4 ∧
    charge (fun b s c => b = true ∧ ¬ P.granted b (s i) ∧ act e f c) = 18 - n / 4 := by
  let P := Policy.portion n hn
  have h₁ : charge (take P i (act e f)) = (n : ℚ)/4 := by
    rw [charge_take]
    change P.weight * mass (act e f) = _
    rw [activation ht]
    norm_num [P, Policy.portion, Policy.weight]
    ring
  let Q : Test I (V → Bool) := fun b s c => b = true ∧ ¬ P.granted b (s i) ∧ act e f c
  have hh := charge_disjoint (A := take P i (act e f)) (B := Q)
    (fun _ _ _ h h' => h'.2.1 h.1)
  have hu : (fun b s c => take P i (act e f) b s c ∨ Q b s c) =
      take .fullHead i (act e f) := by
    ext b s c
    cases b <;> simp [take, Q, P, Policy.portion, Policy.granted, Policy.fullHead]; grind
  rw [hu, h₁, charge_take] at hh
  have he : (𝔼 c, bit (act e f c)) = 1/4 := activation ht
  rw [he] at hh
  norm_num [Policy.fullHead, Policy.weight, Policy.portion] at hh
  refine ⟨h₁, ?_⟩
  change charge Q = _
  linarith only [hh]

theorem split_permission (i : I) (n : ℕ) (hn : n ≤ 72) :
    let P := Policy.portion n hn
    (𝔼 t, 𝔼 s : Draw I, bit (P.granted (heads t) (s i))) = (n : ℚ) / 116 ∧
    (36 ≤ n → 1/2 ≤ 𝔼 s : Draw I, bit (P.granted true (s i))) ∧
    (39 ≤ n → 13/24 ≤ 𝔼 s : Draw I, bit (P.granted true (s i))) := by
  dsimp only
  rw [Policy.head_mean]
  have hh := (Policy.portion n hn).scaled i
  norm_num [Policy.weight, Policy.portion] at hh ⊢
  exact ⟨by linarith, fun h => by linarith [(show (36 : ℚ) ≤ n by exact_mod_cast h)],
    fun h => by linarith [(show (39 : ℚ) ≤ n by exact_mod_cast h)]⟩

theorem bill_real (B : Purchase I V) :
    (bill B : ℝ) = 𝔼 s, (72 * (𝔼 c, ((B true s c).card : ℝ)) +
      44 * (𝔼 c, ((B false s c).card : ℝ))) := by
  unfold bill price
  rw [branches (fun b => 𝔼 s, 𝔼 c, ((B b s c).card : ℚ))]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect]
  simp [Fintype.expect_eq_sum_div_card]

theorem fixed_draw (B : Purchase I V) :
    ∃ s, 72 * (𝔼 c, ((B true s c).card : ℝ)) + 44 * (𝔼 c, ((B false s c).card : ℝ)) ≤
      (bill B : ℝ) := by
  rw [bill_real]
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty
    (le_refl (𝔼 s, (72 * (𝔼 c, ((B true s c).card : ℝ)) +
      44 * (𝔼 c, ((B false s c).card : ℝ)))))
  exact ⟨s, hs⟩

end
end Tuza.Requests

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 Tuza.Requests
open scoped BigOperators
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {a x y u w d : V} {P Q : PageGroup (Sym2 V)} (X : C.RegularIndex)
  {i : Fin (singleCount F)}

/-- A remaining fan Z cannot request on the long edge xu of a fan Y.
The opposite short edge ay would already give a latent omission. -/
theorem no_ZY (h : IsOptimal (triangles G) F) (hi : i ∈ X.otherSites)
    (he : X.entry i = tri a x y) (hn : i ∉ X.latentSites)
    (A : C.FanChoice a x y u) (B : C.FanChoice a y x u)
    (Y : C.SpokeFan w x u d P Q) (hp : P ≠ Q) : False := by
  classical
  exact hn (mem_filter.mpr ⟨hi, s(a, y), by rw [he]; exact tip_edge _ _ _,
    B.by_neighbor h A.openEdge Y hp⟩)

/-- Install a finite permission policy for a collection of sites. -/
theorem pay_from_draw (U : Finset (Fin (singleCount F))) (B : Purchase I V)
    (h : ∀ (K : C.BlockKit) b σ s c, ∀ i ∈ U, ∀ T e k, C.Incidence (X.entry i) T e k →
       ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → Hits (B b s c) T) :
    X.CanPay U (Tuza.Requests.bill B) := by
  obtain ⟨s, hs⟩ := fixed_draw B
  refine ⟨fun b => B b s, ?_, hs⟩
  intro K b σ c i hi T e k H hd hm hh
  obtain ⟨_, hp, ht⟩ := h K b σ s c i hi T e k H hd hm
  exact disjoint_left.mp hh ht hp

/-- Incoming regular protection orders may also be present.
Fix the entire draw vector separately for each earlier observation. -/
theorem extra_from_draw (K : C.BlockKit) (P : X.Plans) (Q : X.Orders)
    (B : (X.sites → Bool) → Equiv.Perm (Sym2 V) → (C.B → Fin 3) → Purchase I V)
    (hc : ∀ s, X.Remainder K Q (fun w π σ b => B w π σ b s)) :
    ∃ Y : X.Extra, X.Remainder K Q Y ∧ X.outside P Y ≤
      ∑ w, P.law w * (𝔼 π, 𝔼 σ, (Tuza.Requests.bill (B w π σ) : ℝ)) := by
  choose draw hdraw using fun w π σ => fixed_draw (B w π σ)
  refine ⟨fun w π σ b => B w π σ b (draw w π σ), ⟨?_, ?_⟩, ?_⟩
  · intro w π σ
    exact (hc (draw w π σ)).other w π σ
  · intro w π σ
    exact (hc (draw w π σ)).shared w π σ
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (expect_le_expect fun π _ => expect_le_expect fun σ _ => hdraw w π σ) (P.law_nonneg _)

end
end Tuza.ColorPlan.RegularIndex
