import Tuza.Gradient

/-! # Lemma 23.4. The mean size of the first derivatives

Here the degree bound is the recursive Walsh condition used for the
fourth moment in Lemma 23.2. Multiplication of the derivative by its
own sign leaves its absolute value unchanged and recovers precisely
the monomials containing that coordinate.
-/

namespace Tuza.DirectGradient
open Finset Tuza.Signs Tuza.Gradient
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {m D : ℕ} {F : Finset (Support m)} {I J : Support m} {a : Support m → ℝ}

private abbrev Degree (d : ℕ) (f : Cube m → ℝ) := Walsh (fun _ => True) d f

private lemma degree_zero (m d : ℕ) : Degree d (0 : Cube m → ℝ) := by
  induction m generalizing d with
  | zero => trivial
  | succ m ih =>
    have hu : evenPart (0 : Cube (m+1) → ℝ) = 0 := by ext; simp [evenPart]
    have hv : oddPart (0 : Cube (m+1) → ℝ) = 0 := by ext; simp [oddPart]
    unfold Degree
    rw [Walsh, hu, hv]
    exact ⟨ih d, ih _, fun _ => rfl⟩

private lemma degree_add {f g : Cube m → ℝ} (hf : Degree D f) (hg : Degree D g) :
    Degree D (f + g) := by
  induction m generalizing D with
  | zero => trivial
  | succ m ih =>
    have hu : evenPart (f + g) = evenPart f + evenPart g := by
      ext; simp [evenPart]; ring
    have hv : oddPart (f + g) = oddPart f + oddPart g := by
      ext; simp [oddPart]; ring
    unfold Degree at *
    rw [Walsh] at hf hg ⊢
    rw [hu, hv]
    exact ⟨ih hf.1 hg.1, ih hf.2.1 hg.2.1, fun h => by rw [hf.2.2 h, hg.2.2 h, add_zero]⟩

private lemma degree_local (s : Support m) (f : Cube m → ℝ)
    (hd : s.card ≤ D) (hf : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y) :
    Degree D f := by
  induction m generalizing D with
  | zero => trivial
  | succ m ih =>
    let t := univ.filter fun i : Fin m => i.succ ∈ s
    have ht : t.card ≤ (s.erase 0).card := by
      apply card_le_card_of_injOn Fin.succ _ (Fin.succ_injective m).injOn
      intro i hi
      exact mem_erase.mpr ⟨Fin.succ_ne_zero i, (mem_filter.mp hi).2⟩
    have ht' : t.card ≤ D := ht.trans (card_erase_le.trans hd)
    have he (b : Bool) (x y : Cube m) (h : ∀ j ∈ t, x j = y j) :
        f (Fin.cons b x) = f (Fin.cons b y) := by
      apply hf
      intro i hi
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa using h j (mem_filter.mpr ⟨mem_univ _, hi⟩)
    unfold Degree
    rw [Walsh]
    refine ⟨ih t _ ht' (fun x y h => by simp only [evenPart, he true x y h, he false x y h]), ?_⟩
    by_cases hs : 0 ∈ s
    · rw [card_erase_of_mem hs] at ht
      have hpos := card_pos.mpr (show s.Nonempty from ⟨0, hs⟩)
      exact ⟨ih t _ (by omega) (fun x y h => by simp only [oddPart, he true x y h, he false x y h]),
        by omega⟩
    have hv : oddPart f = 0 := by
      ext x
      have hy : f (Fin.cons true x) = f (Fin.cons false x) := by
        apply hf
        intro i hi
        cases i using Fin.cases with
        | zero => exact (hs hi).elim
        | succ j => simp
      simp [oddPart, hy]
    rw [hv]
    exact ⟨degree_zero _ _, fun _ => rfl⟩

private lemma degree_sum (F : Finset (Support m)) (a : Support m → ℝ)
    (hd : ∀ I ∈ F, I.card ≤ D) :
    Degree D (fun x => ∑ I ∈ F, a I * chi I x) := by
  have h : (fun x => ∑ I ∈ F, a I * chi I x) = ∑ I ∈ F, fun x => a I * chi I x := by
    ext; simp [sum_apply]
  rw [h]
  refine sum_induction _ (Degree D) (fun _ _ => degree_add) (degree_zero _ _) ?_
  intro I hI
  refine degree_local I _ (hd I hI) ?_
  intro x y hxy
  exact congrArg (a I * ·) (prod_congr rfl fun i hi => by rw [hxy i hi])

/-- The interpolation in Lemma 23.2 applied to the absolute value.
The fourth moment estimate is applied to the original signed polynomial. -/
private lemma second_moment {f : Cube m → ℝ} (hf : Degree D f) :
    (𝔼 x, f x ^ 2) ≤ ((3 : ℝ)^D * (𝔼 x, |f x|)) ^ 2 := by
  have cs (p q r : ℕ) (h : p * 2 = q + r) :
      (𝔼 x, |f x| ^ p) ^ 2 ≤ (𝔼 x, |f x| ^ q) * (𝔼 x, |f x| ^ r) := by
    simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm,
      sq (Fintype.card (Cube m) : ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun x _ => pow_nonneg (abs_nonneg _) _
    · exact fun x _ => pow_nonneg (abs_nonneg _) _
    · intro x _
      rw [← pow_mul, h, pow_add]
  obtain h0 | hpos := (show 0 ≤ (𝔼 x, f x ^ 2) by positivity).eq_or_lt
  · exact h0.ge.trans (sq_nonneg _)
  have h12 := cs 2 1 3 rfl
  have h23 := cs 3 2 4 rfl
  have he (x) : |f x| ^ 4 = f x ^ 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
  simp only [pow_one, sq_abs, he] at h12 h23
  apply le_of_mul_le_mul_left _ (pow_pos hpos 3)
  calc
    _ = ((𝔼 x, f x ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((𝔼 x, |f x|) * (𝔼 x, |f x| ^ 3)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h12 _
    _ = (𝔼 x, |f x|) ^ 2 * (𝔼 x, |f x| ^ 3) ^ 2 := mul_pow _ _ _
    _ ≤ (𝔼 x, |f x|) ^ 2 * ((𝔼 x, f x ^ 2) * ((3 : ℝ)^D * (𝔼 x, f x ^ 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (h23.trans (mul_le_mul_of_nonneg_left (bonami hf) hpos.le)) (sq_nonneg _)
    _ = _ := by ring


/-- Orthogonality of two distinct Walsh characters by flipping
a coordinate contained in exactly one support. -/
private lemma orthogonal (h : I ≠ J) : (𝔼 x, chi I x * chi J x) = 0 := by
  have aux {S T : Support m} (hne : ¬ S ⊆ T) : (𝔼 x, chi S x * chi T x) = 0 := by
    obtain ⟨i, hi, hn⟩ := not_subset.mp hne
    apply expect_flip_zero i
    intro x
    have hT : chi T (Gradient.flip i x) = chi T x := by
      apply prod_congr rfl
      intro j hj
      simp [Gradient.flip, show j ≠ i from fun e => hn (e ▸ hj)]
    rw [chi_flip_of_mem hi, hT, neg_mul]
  by_cases hsub : I ⊆ J
  · simp_rw [mul_comm (chi I _)]
    exact aux fun hh => h (Subset.antisymm hsub hh)
  exact aux hsub

private lemma parseval (F : Finset (Support m)) (a : Support m → ℝ) :
    (𝔼 x, (∑ I ∈ F, a I * chi I x)^2) = ∑ I ∈ F, a I ^ 2 := by
  have he (x : Cube m) :
      (∑ I ∈ F, a I * chi I x)^2 =
        ∑ I ∈ F, ∑ J ∈ F, (a I * a J) * (chi I x * chi J x) := by
    rw [sq, sum_mul]
    apply sum_congr rfl
    intro I _
    rw [mul_sum]
    exact sum_congr rfl fun J _ => by ring
  simp only [he, expect_sum_comm, ← mul_expect]
  apply sum_congr rfl
  intro I hI
  rw [sum_eq_single_of_mem I hI]
  · simp [chi_sq, sq]
  intro J _ hne
  rw [orthogonal hne.symm, mul_zero]

def signAt (x : Cube m) (i : Fin m) : ℝ := if x i then 1 else -1

@[simp] lemma sign_abs (x : Cube m) (i : Fin m) : |signAt x i| = 1 := by
  unfold signAt
  split <;> simp

/-- The polynomial vᵢ in the decomposition g = uᵢ + xᵢvᵢ. -/
def slope (F : Finset (Support m)) (a : Support m → ℝ) (i : Fin m) (x : Cube m) : ℝ :=
  ∑ I ∈ F with i ∈ I, a I * chi (I.erase i) x

lemma sign_slope (F : Finset (Support m)) (a : Support m → ℝ) (i : Fin m) (x : Cube m) :
    signAt x i * slope F a i x = ∑ I ∈ F with i ∈ I, a I * chi I x := by
  rw [slope, mul_sum]
  apply sum_congr rfl
  intro I hI
  rw [mul_left_comm]
  exact congrArg (a I * ·) (mul_prod_erase I _ (mem_filter.mp hI).2)

lemma mean_sign_slope (F : Finset (Support m)) (a : Support m → ℝ) (i : Fin m) :
    (𝔼 x, signAt x i * slope F a i x) = 0 := by
  simp only [sign_slope, expect_sum_comm, ← mul_expect]
  apply sum_eq_zero
  intro I hI
  rw [expect_chi (show I.Nonempty from ⟨i,(mem_filter.mp hI).2⟩), mul_zero]

private lemma slope_bound {R : ℝ} (hR : 1 ≤ R) (a : Support m → ℝ) (i : Fin m)
    (hd : ∀ I ∈ F, I.card ≤ D) (hr : ((F.filter fun I => i ∈ I).card : ℝ) ≤ R) :
    ∑ I ∈ F with i ∈ I, |a I| ≤ Real.sqrt R * ((3 : ℝ)^D * (𝔼 x, |slope F a i x|)) := by
  let T := F.filter fun I => i ∈ I
  have h0 : 0 ≤ R := le_trans zero_le_one hR
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun I => |a I|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hw := degree_sum T a (D := D) (fun I hI => hd I (mem_filter.mp hI).1)
  have hm := second_moment hw
  rw [parseval] at hm
  have hu (x) : |∑ I ∈ T, a I * chi I x| = |slope F a i x| := by
    unfold T
    rw [← sign_slope, abs_mul, sign_abs, one_mul]
  simp only [hu] at hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h0]
  exact hcs.trans (mul_le_mul hr hm (sum_nonneg fun I _ => sq_nonneg _) h0)

def mass (F : Finset (Support m)) (a : Support m → ℝ) := ∑ I ∈ F, |a I|

def totalSlope (F : Finset (Support m)) (a : Support m → ℝ) :=
  ∑ i : Fin m, 𝔼 x, |slope F a i x|

/-- Summing the gradient estimate counts each nonconstant coefficient at least once. -/
lemma mass_le {R : ℝ} (a : Support m → ℝ) (hR : 1 ≤ R)
    (hs : ∀ I ∈ F, I.Nonempty) (hd : ∀ I ∈ F, I.card ≤ D)
    (hr : ∀ i : Fin m, ((F.filter fun I => i ∈ I).card : ℝ) ≤ R) :
    mass F a ≤ Real.sqrt R * (3 : ℝ)^D * totalSlope F a := by
  calc
    _ ≤ ∑ I ∈ F, ∑ _i ∈ I, |a I| := by
      apply sum_le_sum
      intro I hI
      rw [sum_const, nsmul_eq_mul]
      exact le_mul_of_one_le_left (abs_nonneg _)
        (by exact_mod_cast (show 1 ≤ I.card from card_pos.mpr (hs I hI)))
    _ = ∑ i : Fin m, ∑ I ∈ F with i ∈ I, |a I| := by
      simp only [sum_filter]
      rw [sum_comm (s := univ)]
      simp
    _ ≤ ∑ i : Fin m, Real.sqrt R * ((3 : ℝ)^D * (𝔼 x, |slope F a i x|)) :=
      sum_le_sum fun i _ => slope_bound hR a i hd (hr i)
    _ = _ := by rw [totalSlope, mul_assoc, mul_sum]; simp only [mul_sum]

end
end Tuza.DirectGradient
