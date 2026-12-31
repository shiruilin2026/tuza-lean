import Tuza.UnsharedSlots
import Tuza.CreditsPrices

/-! # The long-payment bounds conditional on the permission probabilities (§15)

The number of enabled regular transfers and the slot bounds are
consequences of the graph. The success input is the probability of
omission given a long crossing on heads. -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

namespace Giant
variable (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)
    (I : C.RegularIndex) (B : I.Plans)
include h A

theorem long_options : (C.exteriorBases f).card ≤ 1 := by
  rw [← card_exteriorOptions A.single A.first]
  exact card_le_one.mpr fun _ hx _ hy =>
    (A.long_class h (mem_exteriorOptions.mp hx)).trans
      (A.long_class h (mem_exteriorOptions.mp hy)).symm

include hinj U hl

theorem enabled_slots :
    C.longSlots f r d l ≤ 3 ∧
    (I.enabledUnshared B S f r l).card + C.longSlots f r d l ≤ 4 ∧
    ((C.exteriorBases f).Nonempty →
      (I.enabledUnshared B S f r l).card ≤ 1 ∧ C.longSlots f r d l ≤ 1) := by
  have hb := I.count_enabled (S := S) (f := f) (r := r) (l := l) B h.feasible
  obtain ⟨h₁, h₂, h₃⟩ := A.slot_count h hinj U hl
  refine ⟨h₁, (Nat.add_le_add_right hb _).trans h₂, fun he => ?_⟩
  have hn := card_pos.mpr he
  rw [← card_exteriorOptions A.single A.first] at hn
  obtain ⟨_, ht⟩ := card_pos.mp hn
  obtain ⟨h₄, h₅⟩ := h₃ ⟨_, mem_exteriorOptions.mp ht⟩
  exact ⟨hb.trans h₄, h₅⟩

/-- The five-unit payments include every enabled unshared regular
neighbor and every paid slot. The separate one-unit payment is
reserved for a matched original K. -/
theorem unshared_price (slots paid : ℕ) (hs : slots ≤ C.longSlots f r d l)
    (hp : paid ≤ slots) {success : ℚ}
    (hc : (3 / 4 : ℚ) ^ (slots - paid) ≤ success) :
    22 + 29 + 15 / 2 + 36 * (1 - success) +
      5 * (paid + (I.enabledUnshared B S f r l).card : ℚ) + 1 ≤ 86 := by
  obtain ⟨h₁, h₂, _⟩ := A.enabled_slots h hinj U hl I B
  by_cases hn : 1 ≤ slots
  · have H := Credits.class_U slots paid (I.enabledUnshared B S f r l).card
      hn hp (hs.trans h₁) (by omega) hc
    linarith
  have hzero : slots = 0 := by omega
  have hpaid : paid = 0 := by omega
  have hreg : ((I.enabledUnshared B S f r l).card : ℚ) ≤ 4 := by exact_mod_cast
    (show (I.enabledUnshared B S f r l).card ≤ 4 by omega)
  rw [hzero, hpaid] at hc
  rw [hpaid]
  norm_num at hc ⊢
  linarith

/-- With an exterior long base, either the remaining slot is paid
or the lower bound for a partially dependent split is used. -/
theorem unshared_base_price (hb : (C.exteriorBases f).Nonempty) (paid : Bool)
    {success : ℚ} (hc : (if paid then 5 / 8 else 7 / 16 : ℚ) ≤ success) :
    22 + 29 + 15 / 2 + 36 * (1 - success) +
      5 * ((if paid then 1 else 0) + (I.enabledUnshared B S f r l).card : ℚ) + 1 ≤ 86 := by
  have hn : ((I.enabledUnshared B S f r l).card : ℚ) ≤ 1 := by
    exact_mod_cast ((A.enabled_slots h hinj U hl I B).2.2 hb).1
  cases paid <;> norm_num at hc ⊢ <;> linarith

end Giant
end Tuza.ColorPlan
