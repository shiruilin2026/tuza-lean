import Tuza.Cut
import Tuza.Credits

/-!
# Activation probability for a list of distinct tips (§3)

The target color of each tip may be any function of the two endpoint bits.
This covers both orientations of a demand and a fixed exterior red edge.
-/
namespace Tuza.Cut
open Finset Sym2
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {a b : V}

private def flipAt (z : V) (x : V → Bool) (v : V) : Bool := if v = z then !(x v) else x v

omit [Fintype V] in
private lemma invol (z : V) : Function.Involutive (flipAt z) := by
  intro x
  funext i
  by_cases h : i = z <;> simp [flipAt,h]

/-- The probability of the specified crossing state and no activation. -/
theorem no_activation (he : G.Adj a b) (state : Bool)
    (want : V → Bool → Bool → Bool) (S : Finset V) (ha : a ∉ S) (hb : b ∉ S) :
    (𝔼 x : V → Bool, if same x s(a,b) = state ∧
      (∀ z ∈ S, x z ≠ want z (x a) (x b)) then (1 : ℚ) else 0) =
        Credits.halfPow S.card / 2 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show Credits.halfPow (∅ : Finset V).card = 1 by simp [Credits.halfPow],
      ← edge_half (G := G) (e := s(a,b)) he state]
    apply expect_congr rfl
    intro x _
    split_ifs <;> first | rfl | simp_all
  | @insert z S hz ih =>
    obtain ⟨haz,ha'⟩ := (not_or.mp (mt mem_insert.mpr ha))
    obtain ⟨hbz,hb'⟩ := (not_or.mp (mt mem_insert.mpr hb))
    let f (x : V → Bool) : ℚ := if same x s(a,b) = state ∧
      (∀ v ∈ insert z S, x v ≠ want v (x a) (x b)) then 1 else 0
    have hflip : (𝔼 x, f (flipAt z x)) = 𝔼 x, f x :=
      Fintype.expect_bijective _ (invol z).bijective _ _ fun _ => rfl
    have hsum : (𝔼 x, f (flipAt z x)) + (𝔼 x, f x) = Credits.halfPow S.card / 2 := by
      rw [← expect_add_distrib, ← ih ha' hb']
      apply expect_congr rfl
      intro x _
      have hfix : (∀ v ∈ S, (if v = z then !(x v) else x v) ≠ want v (x a) (x b)) ↔
          ∀ v ∈ S, x v ≠ want v (x a) (x b) := by
        apply forall_congr'
        intro v
        by_cases h : v ∈ S
        · simp [ne_of_mem_of_not_mem h hz]
        · simp [h]
      have hbool (p q : Bool) : (!p) ≠ q ↔ p = q := by cases p <;> cases q <;> decide
      simp only [f,same_mk,forall_mem_insert,flipAt,haz,hbz,
        hfix,hbool,↓reduceIte]
      split_ifs <;> norm_num <;> grind
    change (𝔼 x, f x) = _
    rw [card_insert_of_notMem hz, Credits.halfPow_succ]
    linarith

/-- The list can be empty. Each successful test supplies a contact. -/
theorem activation (he : G.Adj a b) (state : Bool) (want : V → Bool → Bool → Bool)
    (S : Finset V) (ha : a ∉ S) (hb : b ∉ S) :
    (𝔼 x : V → Bool, if same x s(a,b) = state ∧
      (∃ z ∈ S, x z = want z (x a) (x b)) then (1 : ℚ) else 0) =
        (1 - Credits.halfPow S.card) / 2 := by
  have h := no_activation he state want S ha hb
  rw [sub_div, ← edge_half (G := G) (e := s(a,b)) he state, ← h, ← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  by_cases hh : ∃ z ∈ S, x z = want z (x a) (x b)
  · have hn : ¬∀ z ∈ S, x z ≠ want z (x a) (x b) := by
      obtain ⟨z,hz,he⟩ := hh
      exact fun h => h z hz he
    split_ifs <;> norm_num <;> grind
  · have hn : ∀ z ∈ S, x z ≠ want z (x a) (x b) := fun z hz he => hh ⟨z,hz,he⟩
    split_ifs <;> norm_num <;> grind

end Tuza.Cut
