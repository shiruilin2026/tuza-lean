import Tuza.DirectIncidence
import Tuza.CreditsRounding
import Mathlib.Data.Fintype.Sum

/-!
# Fractional choices and a deterministic omission plan (§12)

The inputs are the surviving choices, each assigned to its single and two
different spokes. No fractional solution or equality of objective values is
assumed here.
-/

namespace Tuza.Credits
open Finset

noncomputable section
variable {S E R : Type*} [Fintype S] [Fintype R]
  [DecidableEq S] [DecidableEq E]

/-- The dual mass at a regular single. -/
def mass (owner : R → S) (z : R → ℝ) (s : S) : ℝ :=
  ∑ r with s = owner r, z r

/-- Dual capacity used at a spoke. -/
def usage (e f : R → E) (z : R → ℝ) (a : E) : ℝ :=
  ∑ r with a = e r ∨ a = f r, z r

theorem sum_mass (owner : R → S) (z : R → ℝ) :
    (∑ s, mass owner z s) = ∑ r, z r := by
  unfold mass
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

/-- The primal cover, dual packing, and equality of objectives for the
particular incidence matrix of the ordinary choices. -/
theorem regular_duality [Fintype E] (owner : R → S) (e f : R → E) (hd : ∀ r, e r ≠ f r) :
    ∃ (y : S → ℝ) (w : E → ℝ) (z : R → ℝ),
      (∀ s, 0 ≤ y s) ∧ (∀ a, 0 ≤ w a) ∧
      (∀ r, 1 ≤ y (owner r) + w (e r) + w (f r)) ∧
      (∀ r, 0 ≤ z r) ∧ (∀ s, mass owner z s ≤ 1 / 2) ∧
      (∀ a, usage e f z a ≤ 1) ∧
      (∑ s, y s) / 2 + (∑ a, w a) = ∑ s, mass owner z s := by
  let A (r : R) : Finset (S ⊕ E) := {Sum.inl (owner r), Sum.inr (e r), Sum.inr (f r)}
  let c : S ⊕ E → ℝ := Sum.elim (fun _ => 1 / 2) (fun _ => 1)
  have ha (r : R) : (A r).Nonempty := ⟨Sum.inl (owner r), by simp [A]⟩
  have hc (j : S ⊕ E) : 0 < c j := by cases j <;> norm_num [c]
  obtain ⟨x,z,hx,hr,hz,hcap,heq⟩ := MatrixLP.unit_cover A c ha hc
  refine ⟨fun s => x (.inl s), fun a => x (.inr a), z, fun s => hx _, fun a => hx _,
    ?_, hz, ?_, ?_, ?_⟩
  · intro r
    simpa [A, hd r, add_assoc] using hr r
  · intro s
    simpa [A, c, mass] using hcap (.inl s)
  · intro a
    simpa [A, c, usage] using hcap (.inr a)
  · rw [sum_mass, ← heq, Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, one_mul, ← mul_sum]
    ring

/-- A rounded plan, including the dual certificate used when enabling
regular singles in the full cut. -/
structure RegularPlan (owner : R → S) (e f : R → E) where
  z : R → ℝ
  omitted : Finset S
  bought : Finset E
  distinct : ∀ r, e r ≠ f r
  nonneg : ∀ r, 0 ≤ z r
  singleCap : ∀ s, mass owner z s ≤ 1 / 2
  spokeCap : ∀ a, usage e f z a ≤ 1
  protects : ∀ r, owner r ∈ omitted → e r ∈ bought ∨ f r ∈ bought
  saving : (∑ s, (1 - 2 * mass owner z s)) ≤ (omitted.card : ℝ) - bought.card

/-- Existence for arbitrary finite lists, including empty lists. -/
theorem regular_plan [Finite E] (owner : R → S) (e f : R → E) (hd : ∀ r, e r ≠ f r) :
    Nonempty (RegularPlan owner e f) := by
  let := Fintype.ofFinite E
  obtain ⟨y,w,z,hy,hw,hr,hz,hcap,hsp,heq⟩ := regular_duality owner e f hd
  let rel (s : S) (a b : E) := ∃ r, s = owner r ∧ a = e r ∧ b = f r
  have hrel : ∀ s a b, rel s a b → 1 ≤ y s + w a + w b := by
    rintro _ _ _ ⟨r,rfl,rfl,rfl⟩
    exact hr r
  obtain ⟨A,B,hs,hcover⟩ := omission_saving rel y w (mass owner z) hy hw hrel heq
  refine ⟨⟨z,A,B,hd,hz,hcap,hsp,?_,?_⟩⟩
  · intro r h
    exact hcover _ h _ _ ⟨r,rfl,rfl,rfl⟩
  · rw [← mul_sum] at hs
    linarith

namespace RegularPlan
variable {owner : R → S} {e f : R → E} (P : RegularPlan owner e f)

/-- Probability of enabling the single. -/
def p (s : S) : ℝ := 2 * mass owner P.z s

theorem p_bounds (s : S) : 0 ≤ P.p s ∧ P.p s ≤ 1 := by
  unfold p
  exact ⟨mul_nonneg (by norm_num) (sum_nonneg fun r _ => P.nonneg r),
    by linarith [P.singleCap s]⟩

theorem enabled_choice {s : S} (hp : 0 < P.p s) : ∃ r, owner r = s ∧ 0 < P.z r := by
  by_contra! hn
  have h : mass owner P.z s ≤ 0 :=
    sum_nonpos fun r hr => hn r (mem_filter.mp hr).2.symm
  unfold p at hp
  linarith

private theorem total_usage (T : Finset E) :
    (∑ a ∈ T, usage e f P.z a) =
      ∑ r, ((if e r ∈ T then 1 else 0) + (if f r ∈ T then 1 else 0) : ℝ) * P.z r := by
  simp_rw [usage, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have hi (a : E) : (if a = e r ∨ a = f r then P.z r else 0) =
      (if a = e r then P.z r else 0) + (if a = f r then P.z r else 0) := by
    have := P.distinct r
    split_ifs <;> grind
  simp_rw [hi, sum_add_distrib]
  simp [add_mul, ite_mul]

private theorem total_mass (w : S → ℝ) :
    (∑ s, w s * mass owner P.z s) = ∑ r, w (owner r) * P.z r := by
  simp_rw [mass, sum_filter, mul_sum]
  rw [sum_comm]
  simp [mul_ite]

/-- All the degree estimates from spoke capacities are instances of
this weighted double count. -/
theorem weighted_capacity (T : Finset E) (w : S → ℝ)
    (hw : ∀ r, w (owner r) ≤
      (if e r ∈ T then 1 else 0) + (if f r ∈ T then 1 else 0)) :
    (∑ s, w s * P.p s) ≤ 2 * T.card := by
  have h : (∑ s, w s * mass owner P.z s) ≤ T.card := by
    rw [P.total_mass]
    calc
      _ ≤ ∑ a ∈ T, usage e f P.z a := by
        rw [P.total_usage]
        exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hw r) (P.nonneg r)
      _ ≤ ∑ _a ∈ T, (1 : ℝ) := sum_le_sum fun a _ => P.spokeCap a
      _ = _ := by simp
  calc
    _ = 2 * ∑ s, w s * mass owner P.z s := by
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by unfold p; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

/-- The usual six-spoke argument, for any set of covering spokes. -/
theorem neighbor_bound (N : Finset S) (T : Finset E)
    (hit : ∀ r, owner r ∈ N → e r ∈ T ∨ f r ∈ T) :
    (∑ s ∈ N, P.p s) ≤ 2 * (T.card : ℝ) := by
  have h := P.weighted_capacity T (fun s => if s ∈ N then 1 else 0) (by
    intro r
    specialize hit r
    split_ifs <;> norm_num; grind)
  simpa [ite_mul, ← sum_filter] using h

/-- Reserve both spokes for the fixed single. Taking `T.card = 6` gives
K = 10, and taking `T.card = 5` gives K = 8. -/
theorem reserved_bound (s : S) (N : Finset S) (T : Finset E) (hs : s ∉ N)
    (hit : ∀ r, owner r ∈ N → e r ∈ T ∨ f r ∈ T)
    (own : ∀ r, owner r = s → e r ∈ T ∧ f r ∈ T) :
    (∑ a ∈ N, P.p a) ≤ (2 * (T.card : ℝ) - 2) + 2 * (1 - P.p s) := by
  let w (a : S) : ℝ := (if a ∈ N then 1 else 0) + (if a = s then 2 else 0)
  have h := P.weighted_capacity T w (by
    intro r
    specialize hit r
    specialize own r
    unfold w
    split_ifs <;> norm_num <;> grind)
  simp [w, add_mul, ite_mul, sum_add_distrib] at h
  linarith

end RegularPlan
end
end Tuza.Credits
