import Tuza.RegularTests

/-! # Expected correction costs for the two cut branches

The payment is an actual set of crossing demands. The expectation uses
independent uniform permutations, vertex bits and block matchings.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2
open Tuza.Credits (bit halfPow phi Row)
open Tuza.Credits.Priority (earlier rank_mean)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (X : C.RegularIndex) (K : C.BlockKit) (s : X.sites) (e : Sym2 V)
    (w : X.sites → Bool) (Q : C.Requests e) (coin : Bool)

def tries : Prop := w s = true ∧ X.degree s e w + Q.both.card + Q.heads.card < 15

def payment (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) : Finset (Sym2 V) :=
  if Cut.same c e = false ∧ ¬ (X.tries s e w Q ∧ K.skip coin e (X.tests s e w Q π coin) σ c)
  then {e} else ∅

def mean : ℚ := 𝔼 π, 𝔼 c, 𝔼 σ, ((X.payment K s e w Q coin π c σ).card : ℚ)

def success : ℚ := 𝔼 π, K.chance coin e (X.tests s e w Q π coin)

def cost : ℚ := 72 * X.mean K s e w Q true + 44 * X.mean K s e w Q false

theorem mean_add (he : e ∈ G.edgeSet) :
    X.mean K s e w Q coin + (if X.tries s e w Q then X.success K s e w Q coin else 0) = 1 / 2 := by
  let gain (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) :=
    bit (X.tries s e w Q ∧ K.skip coin e (X.tests s e w Q π coin) σ c)
  have eq : (if X.tries s e w Q then X.success K s e w Q coin else 0) =
      𝔼 π, 𝔼 c, 𝔼 σ, gain π c σ := by
    by_cases ht : X.tries s e w Q
    · simp [ht,gain,success,BlockKit.chance]
    simp [ht,gain,bit]
  have point (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) :
      ((X.payment K s e w Q coin π c σ).card : ℚ) + gain π c σ =
        (if Cut.same c e = false then 1 else 0) := by
    by_cases hg : X.tries s e w Q ∧ K.skip coin e (X.tests s e w Q π coin) σ c
    · rw [payment,ite_eq_right (fun h => h.2 hg)]
      simp [gain,hg.1,hg.2,hg.2.1.1]
    rw [payment]
    simp [gain,hg]
    split <;> simp
  rw [eq,mean,← expect_add_distrib]
  simp_rw [← expect_add_distrib,point,Fintype.expect_const,Cut.edge_half he]

theorem success_lb (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (d : ℚ) (hd : 0 ≤ d)
    (H : ∀ π, d * halfPow ((X.tests s e w Q π coin).card + 1) ≤
      K.chance coin e (X.tests s e w Q π coin)) :
    halfPow (Q.both.card + if coin then Q.heads.card else 0) * d *
      phi (X.degree s e w) ≤ X.success K s e w Q coin := by
  let A := X.opposing s e w
  let m := Q.both.card + if coin then Q.heads.card else 0
  have ht (π : Equiv.Perm (Sym2 V)) :
      (halfPow m * d / 2) * halfPow (earlier π e A).card ≤
        K.chance coin e (X.tests s e w Q π coin) := by
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left
      (Credits.halfPow_anti (Nat.succ_le_succ (X.tests_card s e w Q π coin))) hd) (H π))
    change _ ≤ d * halfPow ((earlier π e A).card + m + 1)
    rw [Credits.halfPow_succ,Credits.halfPow_add (earlier π e A).card m]
    exact le_of_eq (by ring)
  have hp := expect_le_expect (s := univ) (fun π _ => ht π)
  rw [← mul_expect,rank_mean A (X.off_opposing s e w h.feasible),
    show A.card = _ from X.opposing_card s e w h hi] at hp
  exact le_trans (le_of_eq (by change halfPow m * _ * _ = _; ring)) hp

theorem branch_credit {a : Row} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (he : e ∈ G.edgeSet) (hb : e ∈ C.blue) (D : C.Risk e a) :
    Credits.G a (X.degree s e w) Q.both.card Q.heads.card ≤
    72 * X.success K s e w Q true + 44 * X.success K s e w Q false + Q.fee := by
  have ha : 0 ≤ a.a / 2 := by cases a <;> norm_num [Row.a]
  have ht : 0 ≤ a.b Q.both.card / 2 := by
    cases a <;> norm_num [Row.b]
    split <;> norm_num
  rw [Requests.fee,← add_assoc]
  refine Credits.branch_credit a _ _ _ (X.success_lb K s e w Q true h hi _ ha ?_) ?_
  · intro π
    exact K.row_head h.feasible (X.tests_ok s e w Q π true h.feasible) he D
  simpa using X.success_lb K s e w Q false h hi _ ht fun π =>
    K.row_tail h.feasible (X.tests_ok s e w Q π false h.feasible) he D hb Q.both.card

theorem cost_forced (he : e ∈ G.edgeSet) (hn : ¬ X.tries s e w Q) :
    X.cost K s e w Q = 58 := by
  have ha := X.mean_add K s e w Q true he
  have hb := X.mean_add K s e w Q false he
  rw [ite_eq_right hn] at ha hb
  unfold cost
  linarith

theorem cost_enabled {a : Row} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (he : e ∈ G.edgeSet) (hb : e ∈ C.blue) (D : C.Risk e a) (hw : w s = true) :
    X.cost K s e w Q + Credits.localG a (X.degree s e w) Q.both.card Q.heads.card ≤
      58 + Q.fee := by
  unfold Credits.localG
  split
  · rename_i hx
    rw [X.cost_forced K s e w Q he (fun ht => not_lt.mpr hx ht.2)]
    unfold Requests.fee
    exact le_rfl
  rename_i hx
  have ht : X.tries s e w Q := ⟨hw,lt_of_not_ge hx⟩
  have ha := X.mean_add K s e w Q true he
  have hb' := X.mean_add K s e w Q false he
  rw [ite_eq_left ht] at ha hb'
  unfold cost
  linarith only [ha,hb',X.branch_credit K s e w Q h hi he hb D]
end
end Tuza.ColorPlan.RegularIndex
