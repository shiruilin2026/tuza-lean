import Tuza.PaymentComparison

/-! # Counting purchases in separate local terms (§§17.2, 23)

Distinct sites may buy the same edge. Their union is used in the cover.
An upper bound recorded as a sum retains the dependence on few bits of
each individual charge even if the union has many contributors.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) (P : X.Plans) (Q : X.Orders) {Y : X.Extra}

abbrev Amount := (X.sites → Bool) → Equiv.Perm (Sym2 V) → (C.B → Fin 3) →
  Bool → (V → Bool) → ℝ

def totalCharge (a : X.Amount) := ∑ w, P.law w *
  (𝔼 π, 𝔼 σ, (72 * (𝔼 c, a w π σ true c) + 44 * (𝔼 c, a w π σ false c)))

def Accounts (Y : X.Extra) (a : X.Amount) : Prop :=
  ∀ w π σ b c, ((Y w π σ b c).card : ℝ) ≤ a w π σ b c

def LocalAmount (a : X.Amount) (d : ℕ) (B : ℝ) : Prop :=
  ∀ w π σ, Cut.IntegerBill d B (fun x => a w π σ true (Cut.color x))

variable {a : X.Amount} (H : X.Accounts Y a) (D : X.Remainder K Q Y)

def itemized (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (H : X.Accounts Y a) (D : X.Remainder K Q Y) (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V))
    (σ : C.B → Fin 3) : C.Corrections K where
  pairs := σ
  edges b c := X.corrections K Q w b π c σ ∪ Y w π σ b c
  count b c := (X.corrections K Q w b π c σ).card + a w π σ b c
  covers := X.protects K Q h hi D w π σ
  pays b c := by
    have hc := (Nat.cast_le (α := ℝ)).mpr (card_union_le (X.corrections K Q w b π c σ) (Y w π σ b c))
    rw [Nat.cast_add] at hc
    exact hc.trans (add_le_add le_rfl (H w π σ b c))

include h hi H D
theorem itemized_mean :
    (∑ w, P.law w * (𝔼 π, 𝔼 σ, (X.itemized K Q h hi H D w π σ).weight)) =
      X.expected K P Q + X.totalCharge P a := by
  unfold expected totalCharge
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [X.totalMean_real K Q w true,X.totalMean_real K Q w false,← mul_add]
  simp only [Corrections.weight,itemized,expect_add_distrib,← mul_expect]
  ring

theorem itemized_local {d : ℕ} {b : ℝ} (hh : X.LocalAmount a d b) (w π σ) :
    Cut.IntegerBill (max 17 d) (2 * packingNumber G + b)
      (fun x => (X.itemized K Q h hi H D w π σ).count true (Cut.color x)) :=
  (X.corrections_integer K Q w π σ h hi).add (hh w π σ)

theorem settle_items (hm : X.ExtraBuys Y) (budget : X.totalCharge P a + X.totalOrders P Q ≤ X.allowance) :
    ∃ w π σ, ∃ L : X.Balanced K P, L.rule = X.itemized K Q h hi H D w π σ := by
  have hh := X.itemized_mean h hi K P Q H D
  obtain ⟨w,hw⟩ := X.favorable P fun w => 𝔼 π, 𝔼 σ, (X.itemized K Q h hi H D w π σ).weight
  rw [hh] at hw
  obtain ⟨π,_,hπ⟩ := exists_le_of_expect_le univ_nonempty hw
  obtain ⟨σ,_,hσ⟩ := exists_le_of_expect_le univ_nonempty hπ
  obtain ⟨R,hR⟩ := X.latent_repair h hi P
  refine ⟨w,π,σ,⟨X.itemized K Q h hi H D w π σ,fun c r hr hc => mem_union_right _ (hm w π σ c r hr hc),
    R,by rw [X.net_saving]; exact hR,?_⟩,rfl⟩
  have hp := X.regular_ledger K P Q h hi
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) X.simple_count
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) X.remaining_count
  have h₃ := congrArg (Nat.cast : ℕ → ℝ) X.closed_count
  rw [Nat.cast_add] at h₁ h₂ h₃
  rw [X.net_total P]
  unfold allowance totalOrders extraCredit at budget
  linarith only [h₁,h₂,h₃,hp,hσ,budget]

end
end Tuza.ColorPlan.RegularIndex
