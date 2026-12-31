import Tuza.RegularBits
import Tuza.Activation

/-! # Tails with few marks, §9

Flip all nonanchor bits in the reserve block at once. This pairs a
configuration with at most one agreement with each configuration
having at least two. A second flip, at a new tip, can be used even
when the reserve block and the additional block meet.
-/
namespace Tuza.Cut
open Finset Sym2 Credits
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {a b u v t : V}
  {G : SimpleGraph V} {S : Finset V}

def switchOn (S : Finset V) (c : V → Bool) (v : V) :=
  if v ∈ S then !(c v) else c v

omit [Fintype V] in
theorem switch_invol (S : Finset V) : Function.Involutive (switchOn S) := by
  intro c
  funext i
  by_cases hi : i ∈ S <;> simp [switchOn,hi]

/-- Average a pointwise estimate over a pair of complementary configurations. -/
theorem switch_mean (S : Finset V) (f g : (V → Bool) → ℚ)
    (h : ∀ c, f c ≤ g c + g (switchOn S c)) :
    (𝔼 c, f c) ≤ 2 * 𝔼 c, g c := by
  have eq : (𝔼 c, g (switchOn S c)) = 𝔼 c, g c :=
    Fintype.expect_bijective _ (switch_invol S).bijective _ _ fun _ => rfl
  have hle := expect_le_expect (s := univ) fun c _ => h c
  rwa [expect_add_distrib,eq,← two_mul] at hle

/-- The old demand crosses and the unique exterior option stays inactive. -/
def off (a b u : V) (want : Bool → Bool → Bool) (c : V → Bool) : Prop :=
  same c s(a,b) = false ∧ c u ≠ want (c a) (c b)

theorem off_mean (he : G.Adj a b) (ha : a ≠ u) (hb : b ≠ u)
    (want : Bool → Bool → Bool) :
    (𝔼 c, bit (off a b u want c)) = 1/4 := by
  have H := no_activation he false (fun _ => want) {u} (by simpa using ha) (by simpa using hb)
  norm_num [bit,off,Credits.halfPow] at H ⊢
  exact H

/-- In the application S is empty or the three other block vertices. -/
def few (S : Finset V) (t : V) (c : V → Bool) : Prop :=
  (S.filter (fun i => c i = c t)).card ≤ 1

omit [Fintype V] in
theorem few_or_switch (ht : t ∉ S) (hc : S.card ≤ 3) (c : V → Bool) :
    few S t c ∨ few S t (switchOn S c) := by
  have hf : S.filter (fun i => switchOn S c i = switchOn S c t) =
      S.filter (fun i => ¬ c i = c t) := by
    apply filter_congr
    intro i hi
    cases hi' : c i <;> cases ht' : c t <;> simp [switchOn,ht,hi,hi',ht']
  unfold few
  rw [hf]
  have := card_filter_add_card_filter_not (s := S) (fun i => c i = c t)
  omega

def safe (a b u t : V) (S : Finset V) (want : Bool → Bool → Bool) (c : V → Bool) : Prop :=
  off a b u want c ∧ few S t c

theorem safe_mean (he : G.Adj a b) (ha : a ≠ u) (hb : b ≠ u)
    (want : Bool → Bool → Bool) (hn : S.card ≤ 3)
    (h₁ : a ∉ S) (h₂ : b ∉ S) (h₃ : u ∉ S) (h₄ : t ∉ S) :
    1/8 ≤ 𝔼 c, bit (safe a b u t S want c) := by
  suffices (𝔼 c, bit (off a b u want c)) ≤ 2 * 𝔼 c, bit (safe a b u t S want c) by
    rw [off_mean he ha hb] at this
    linarith
  apply switch_mean S
  intro c
  rcases few_or_switch h₄ hn c with h|h
  · exact le_add_of_le_of_nonneg (bit_le fun e => ⟨e,h⟩) (bit_nonneg _)
  · refine le_add_of_nonneg_of_le (bit_nonneg _) (bit_le fun e => ⟨?_,h⟩)
    simpa [off,switchOn,h₁,h₂,h₃] using e

end
end Tuza.Cut
