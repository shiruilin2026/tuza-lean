import Tuza.Signs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset

/-!
# Bounded occurrences (Lemma 23.4)

A direct proof using a Riesz product gives a somewhat stronger bound.
Greedily select disjoint monomials such that no support contains two of
the selected supports. The product of factors `1 ± χ_I` then tests
exactly the selected coefficients and the constant term. Choosing the
signs against the coefficients bounds their total absolute value by the
constant term. A counting argument controls the cost of greedy selection.
-/

namespace Tuza.Gradient

open Finset Tuza.Signs
open scoped BigOperators
noncomputable section

abbrev Support (m : ℕ) := Finset (Fin m)

variable {m : ℕ} {F C : Finset (Support m)} {I J S : Support m}

/-- A Walsh character. -/
def chi (I : Support m) (x : Cube m) : ℝ :=
  ∏ i ∈ I, if x i then 1 else -1

@[simp] lemma chi_empty (x : Cube m) : chi ∅ x = 1 := by simp [chi]

@[simp] lemma chi_true (I : Support m) : chi I (fun _ => true) = 1 := by simp [chi]

lemma chi_abs (I : Support m) (x : Cube m) : |chi I x| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  apply prod_eq_one
  intro i _
  split <;> simp

lemma chi_sq (I : Support m) (x : Cube m) : chi I x * chi I x = 1 := by
  rw [← sq, ← sq_abs, chi_abs, one_pow]

lemma chi_cancel (h : I ⊆ S) (x : Cube m) : chi S x * chi I x = chi (S \ I) x := by
  have heq : chi (S \ I) x * chi I x = chi S x := prod_sdiff h
  rw [← heq, mul_assoc, chi_sq, mul_one]

def flip (i : Fin m) (x : Cube m) : Cube m :=
  fun j => if j = i then !x j else x j

private lemma flip_involutive (i : Fin m) : Function.Involutive (flip i) := by
  intro x
  ext j
  by_cases h : j = i <;> simp [flip, h]

private lemma chi_flip_of_notMem {i : Fin m} (hi : i ∉ I) (x : Cube m) :
    chi I (flip i x) = chi I x := by
  apply prod_congr rfl
  intro j hj
  simp [flip, show j ≠ i from fun e => hi (e ▸ hj)]

lemma chi_flip_of_mem {i : Fin m} (hi : i ∈ I) (x : Cube m) :
    chi I (flip i x) = -chi I x := by
  have h (y : Cube m) :
      chi I y = (if y i then (1 : ℝ) else -1) * chi (I.erase i) y :=
    (mul_prod_erase I _ hi).symm
  rw [h, h x, chi_flip_of_notMem (notMem_erase _ _)]
  cases hx : x i <;> simp [flip, hx]

lemma expect_flip_zero (i : Fin m) (f : Cube m → ℝ)
    (h : ∀ x, f (flip i x) = -f x) : (𝔼 x, f x) = 0 := by
  have he : (𝔼 x, -f x) = 𝔼 x, f x :=
    Fintype.expect_bijective (flip i) (flip_involutive i).bijective _ _ fun x => (h x).symm
  rw [expect_neg_distrib] at he
  linarith

lemma expect_chi (h : I.Nonempty) : (𝔼 x, chi I x) = 0 := by
  obtain ⟨i, hi⟩ := h
  exact expect_flip_zero i _ (chi_flip_of_mem hi)

/-- The two chosen supports are disjoint, and no member of `F` contains both. -/
def Separate (F : Finset (Support m)) (I J : Support m) : Prop :=
  Disjoint I J ∧ ∀ K ∈ F, I ⊆ K → ¬ J ⊆ K

lemma Separate.symm (h : Separate F I J) : Separate F J I :=
  ⟨h.1.symm, fun K hK hJ hI => h.2 K hK hI hJ⟩

/-- The forbidden neighbors include each subset of every support meeting `I`. -/
def neighbors (F : Finset (Support m)) (I : Support m) : Finset (Support m) :=
  I.biUnion fun i => (F.filter fun K => i ∈ K).biUnion Finset.powerset

lemma neighbors_of_mem (hK : S ∈ F) (h : ∃ i ∈ I, i ∈ S) (hJ : J ⊆ S) :
    J ∈ neighbors F I := by
  obtain ⟨i, hi, his⟩ := h
  exact mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr
    ⟨S, mem_filter.mpr ⟨hK, his⟩, mem_powerset.mpr hJ⟩⟩

lemma separate_of_not_neighbor (hI : I.Nonempty) (hJ : J ∈ F)
    (hn : J ∉ neighbors F I) : Separate F I J := by
  obtain ⟨i, hi⟩ := hI
  refine ⟨disjoint_left.mpr ?_, ?_⟩
  · intro j hj h
    exact hn (neighbors_of_mem hJ ⟨j, hj, h⟩ (Subset.refl _))
  · intro K hK hik hjk
    exact hn (neighbors_of_mem hK ⟨i, hi, hik hi⟩ hjk)

private lemma card_union_real {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (B : ℝ) (h : ∀ a ∈ s, ((t a).card : ℝ) ≤ B) :
    ((s.biUnion t).card : ℝ) ≤ s.card * B := by
  calc
    _ ≤ ((∑ a ∈ s, (t a).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ a ∈ s, ((t a).card : ℝ) := by simp
    _ ≤ ∑ _a ∈ s, B := sum_le_sum h
    _ = _ := by simp

lemma card_neighbors {D : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (hd : ∀ K ∈ F, K.card ≤ D) (hr : ∀ i : Fin m, ((F.filter fun K => i ∈ K).card : ℝ) ≤ R)
    (hi : I ∈ F) : ((neighbors F I).card : ℝ) ≤ D * (R * (2 : ℝ)^D) := by
  have hr0 : 0 ≤ R := by linarith
  unfold neighbors
  refine le_trans (card_union_real _ _ (R * (2 : ℝ)^D) ?_)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd I hi)) (by positivity))
  intro i _
  refine le_trans (card_union_real _ _ ((2 : ℝ)^D) ?_)
    (mul_le_mul_of_nonneg_right (hr i) (by positivity))
  intro K hK
  rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (hd K (mem_filter.mp hK).1)

/-- A greedy set contains a fixed fraction of the total weight whenever
every forbidden neighborhood has bounded size. -/
lemma greedy (w : Support m → ℝ) (hw : ∀ I, 0 ≤ w I)
    (hs : ∀ I ∈ F, I.Nonempty) {B : ℝ}
    (hb : ∀ I ∈ F, ((neighbors F I).card : ℝ) ≤ B) (T : Finset (Support m)) (ht : T ⊆ F) :
    ∃ C ⊆ T, (C : Set (Support m)).Pairwise (Separate F) ∧
      ∑ I ∈ T, w I ≤ B * ∑ I ∈ C, w I := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T = ∅
    · subst T
      exact ⟨∅, Subset.refl _, by simp, by simp⟩
    obtain ⟨I, hi, hmax⟩ := T.exists_max_image w (nonempty_iff_ne_empty.mpr he)
    have hine := hs I (ht hi)
    let U := T ∩ neighbors F I
    have hut : U ⊆ T := inter_subset_left
    have hiu : I ∈ U := by
      obtain ⟨i, h⟩ := hine
      exact mem_inter.mpr ⟨hi, neighbors_of_mem (ht hi) ⟨i, h, h⟩ (Subset.refl _)⟩
    obtain ⟨C, hc, hpair, hsum⟩ := ih (T \ U) (sdiff_ssubset hut ⟨I, hiu⟩)
      (sdiff_subset.trans ht)
    have hinc : I ∉ C := fun h => (mem_sdiff.mp (hc h)).2 hiu
    have hsep (J : Support m) (hj : J ∈ C) : Separate F I J := by
      obtain ⟨hjt, hju⟩ := mem_sdiff.mp (hc hj)
      exact separate_of_not_neighbor hine (ht hjt) fun h => hju (mem_inter.mpr ⟨hjt, h⟩)
    refine ⟨insert I C, insert_subset hi (hc.trans sdiff_subset), ?_, ?_⟩
    · intro K hK L hL hne
      rcases mem_insert.mp hK with rfl | hk
      · rcases mem_insert.mp hL with rfl | hl
        · exact (hne rfl).elim
        · exact hsep L hl
      · rcases mem_insert.mp hL with rfl | hl
        · exact (hsep K hk).symm
        · exact hpair hk hl hne
    · have hcost : ∑ J ∈ U, w J ≤ B * w I := by
        calc
          _ ≤ ∑ _J ∈ U, w I := sum_le_sum fun J hJ => hmax J (hut hJ)
          _ = (U.card : ℝ) * w I := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (card_le_card (show U ⊆ neighbors F I from inter_subset_right))).trans
              (hb I (ht hi))) (hw I)
      rw [← sum_sdiff hut, sum_insert hinc, mul_add, add_comm (B * w I)]
      exact add_le_add hsum hcost

/-- Riesz product with weights supplied by the user. -/
def density (b : Support m → ℝ) (C : Finset (Support m)) (x : Cube m) : ℝ :=
  ∏ I ∈ C, (1 + b I * chi I x)

private lemma density_flip {i : Fin m} (b : Support m → ℝ) (h : ∀ J ∈ C, i ∉ J)
    (x : Cube m) : density b C (flip i x) = density b C x := by
  apply prod_congr rfl
  intro J hj
  rw [chi_flip_of_notMem (h J hj)]

/-- An unmatched coordinate makes a character orthogonal to the product. -/
private lemma extra_factor_zero (b : Support m → ℝ)
    (hd : ∀ J ∈ C, Disjoint I J) (hi : ¬ I ⊆ S) :
    (𝔼 x, chi S x * chi I x * density b C x) = 0 := by
  obtain ⟨i, hii, his⟩ := not_subset.mp hi
  apply expect_flip_zero i
  intro x
  rw [chi_flip_of_mem hii, chi_flip_of_notMem his,
    density_flip b (fun J hJ => disjoint_left.mp (hd J hJ) hii)]
  ring

private lemma density_insert (b : Support m → ℝ) (h : I ∉ C) (S : Support m) :
    (𝔼 x, chi S x * density b (insert I C) x) =
      (𝔼 x, chi S x * density b C x) +
        b I * (𝔼 x, chi S x * chi I x * density b C x) := by
  rw [mul_expect, ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  unfold density
  rw [prod_insert h]
  ring

/-- On the original monomials, and even on their subsets, the only terms
from the product that survive averaging are single chosen factors. -/
lemma density_moment (b : Support m → ℝ) (hs : ∀ K ∈ F, K.Nonempty)
    (hc : C ⊆ F) (hp : (C : Set (Support m)).Pairwise (Separate F))
    (hS : S = ∅ ∨ ∃ K ∈ F, S ⊆ K) :
    (𝔼 x, chi S x * density b C x) =
      if S = ∅ then 1 else if S ∈ C then b S else 0 := by
  induction C using Finset.induction_on generalizing S with
  | empty =>
    by_cases h : S = ∅
    · subst S
      simp [density]
    · simp [density, h, expect_chi (nonempty_iff_ne_empty.mpr h)]
  | @insert I C hnot ih =>
    have hif := hc (mem_insert_self _ _)
    have hsub : C ⊆ insert I C := subset_insert _ _
    have hcf := hsub.trans hc
    have hpair : (C : Set (Support m)).Pairwise (Separate F) :=
      fun _ hj _ hk => hp (hsub hj) (hsub hk)
    have hsep (J : Support m) (hj : J ∈ C) : Separate F I J :=
      hp (mem_insert_self _ _) (hsub hj) fun h => hnot (h.symm ▸ hj)
    rw [density_insert b hnot, ih hcf hpair hS]
    by_cases h : I ⊆ S
    · have hne := (hs I hif).mono h
      obtain ⟨K, hk, hsk⟩ := hS.resolve_left hne.ne_empty
      have hsmall (J : Support m) (hj : J ⊆ S) : J ∉ C :=
        fun hin => (hsep J hin).2 K hk (h.trans hsk) (hj.trans hsk)
      have hdiff : S \ I = ∅ ↔ S = I :=
        ⟨fun he => Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) h,
         fun he => sdiff_eq_empty_iff_subset.mpr he.subset⟩
      simp only [chi_cancel h]
      rw [ih hcf hpair (.inr ⟨K, hk, sdiff_subset.trans hsk⟩)]
      by_cases he : S = I
      · subst S
        simp [hne.ne_empty, hnot]
      · simp [hne.ne_empty, hdiff, he, hsmall S (Subset.refl _), hsmall _ sdiff_subset]
    · have hne : S ≠ I := fun he => h he.symm.subset
      rw [extra_factor_zero b (fun J hj => (hsep J hj).1) h]
      simp [hne]

/-- A polynomial given by its constant term and the list of nonconstant
monomials. Distinct supports correspond to distinct monomials. -/
def eval (c : ℝ) (F : Finset (Support m)) (a : Support m → ℝ) (x : Cube m) : ℝ :=
  c + ∑ I ∈ F, a I * chi I x

lemma mean (c : ℝ) (a : Support m → ℝ) (hs : ∀ K ∈ F, K.Nonempty) :
    (𝔼 x, eval c F a x) = c := by
  unfold eval
  rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  have hzero (I : Support m) (hi : I ∈ F) : (𝔼 x, a I * chi I x) = 0 := by
    rw [← mul_expect, expect_chi (hs I hi), mul_zero]
  rw [sum_eq_zero hzero, add_zero]

lemma weighted_mean (c : ℝ) (a b : Support m → ℝ) (hs : ∀ K ∈ F, K.Nonempty)
    (hc : C ⊆ F) (hp : (C : Set (Support m)).Pairwise (Separate F)) :
    (𝔼 x, eval c F a x * density b C x) = c + ∑ I ∈ C, a I * b I := by
  have hbase : (𝔼 x, density b C x) = 1 := by
    simpa using density_moment b hs hc hp (S := ∅) (.inl rfl)
  have hcoef (I : Support m) (hi : I ∈ F) :
      (𝔼 x, a I * chi I x * density b C x) = if I ∈ C then a I * b I else 0 := by
    simp only [mul_assoc, ← mul_expect]
    rw [density_moment b hs hc hp (.inr ⟨I, hi, Subset.refl _⟩), ite_eq_right (hs I hi).ne_empty]
    split <;> simp
  simp only [eval, add_mul, sum_mul, expect_add_distrib, expect_sum_comm]
  rw [← mul_expect, hbase, mul_one, sum_congr rfl hcoef, sum_ite_mem, inter_eq_right.mpr hc]

private def against (a : Support m → ℝ) (I : Support m) : ℝ := if 0 ≤ a I then -1 else 1

private lemma density_nonneg (a : Support m → ℝ) (C : Finset (Support m)) (x : Cube m) :
    0 ≤ density (against a) C x := by
  apply prod_nonneg
  intro I _
  have ⟨hl, hu⟩ := abs_le.mp (chi_abs I x).le
  unfold against
  split <;> linarith

lemma selected_mass {c : ℝ} {a : Support m → ℝ} (hg : ∀ x, 0 ≤ eval c F a x)
    (hs : ∀ K ∈ F, K.Nonempty) (hc : C ⊆ F) (hp : (C : Set (Support m)).Pairwise (Separate F)) :
    ∑ I ∈ C, |a I| ≤ c := by
  have h : 0 ≤ (𝔼 x, eval c F a x * density (against a) C x) :=
    expect_nonneg fun x _ => mul_nonneg (hg x) (density_nonneg a C x)
  have hb (I : Support m) (_ : I ∈ C) : a I * against a I = -|a I| := by
    unfold against
    split
    · next hi => simp [abs_of_nonneg hi]
    · next hi => simp [abs_of_neg (lt_of_not_ge hi)]
  rw [weighted_mean c a (against a) hs hc hp, sum_congr rfl hb, sum_neg_distrib] at h
  linarith

/-- A stronger form, before simplifying the numerical constant. -/
theorem gradient_strong {D : ℕ} {R c : ℝ} {a : Support m → ℝ} (hR : 1 ≤ R)
    (hs : ∀ K ∈ F, K.Nonempty) (hd : ∀ K ∈ F, K.card ≤ D)
    (hr : ∀ i : Fin m, ((F.filter fun K => i ∈ K).card : ℝ) ≤ R)
    (hg : ∀ x, 0 ≤ eval c F a x) :
    eval c F a (fun _ => true) ≤ (1 + D * (R * (2 : ℝ)^D)) * (𝔼 x, eval c F a x) := by
  obtain ⟨C, hc, hp, hw⟩ := greedy (fun I => |a I|) (fun _ => abs_nonneg _)
    hs (fun _ hi => card_neighbors hR hd hr hi) F (Subset.refl _)
  have hr0 : 0 ≤ R := by linarith
  rw [mean c a hs, add_mul, one_mul]
  simp only [eval, chi_true, mul_one]
  refine add_le_add le_rfl (le_trans (sum_le_sum fun I _ => le_abs_self (a I)) ?_)
  exact hw.trans (mul_le_mul_of_nonneg_left (selected_mass hg hs hc hp) (by positivity))

private lemma constant_bound (D : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    1 + D * (R * (2 : ℝ)^D) ≤ 8 * R * (3 : ℝ)^(3*D) := by
  have hr : 0 ≤ R := by linarith
  have hd : (D : ℝ) ≤ (2 : ℝ)^D := by
    exact_mod_cast (Nat.lt_two_pow_self (n := D)).le
  have hp : (1 : ℝ) ≤ R * (3 : ℝ)^(3*D) :=
    one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by norm_num))
  have hk : D * (R * (2 : ℝ)^D) ≤ R * (3 : ℝ)^(3*D) := by
    calc
      _ ≤ (2 : ℝ)^D * (R * (2 : ℝ)^D) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = R * (2 * 2 : ℝ)^D := by rw [mul_pow]; ring
      _ ≤ R * (3 : ℝ)^(3*D) := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) D) hr
  linarith

/-- Lemma 23.4 for a list of nonconstant Walsh supports and a real occurrence bound. -/
theorem gradient {D : ℕ} {R c : ℝ} {a : Support m → ℝ} (hR : 1 ≤ R)
    (hs : ∀ K ∈ F, K.Nonempty) (hd : ∀ K ∈ F, K.card ≤ D)
    (hr : ∀ i : Fin m, ((F.filter fun K => i ∈ K).card : ℝ) ≤ R)
    (hg : ∀ x, 0 ≤ eval c F a x) :
    eval c F a (fun _ => true) / (8 * R * (3 : ℝ)^(3*D)) ≤ 𝔼 x, eval c F a x := by
  have hrpos : 0 < R := by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm (𝔼 x, eval c F a x)]
  exact (gradient_strong hR hs hd hr hg).trans
    (mul_le_mul_of_nonneg_right (constant_bound D hR) (expect_nonneg fun x _ => hg x))

/-- Lemma 23.4 with coefficients indexed by all subsets. Only the
monomials with a nonzero coefficient count toward `R`. -/
theorem gradient_of_occurrences {D : ℕ} {R : ℝ} {a : Support m → ℝ} {g : Cube m → ℝ}
    (hR : 1 ≤ R) (hd : ∀ I, a I ≠ 0 → I.card ≤ D)
    (hr : ∀ i : Fin m, ((univ.filter fun I : Support m => i ∈ I ∧ a I ≠ 0).card : ℝ) ≤ R)
    (hpoly : ∀ x, g x = ∑ I, a I * chi I x) (hg : ∀ x, 0 ≤ g x) :
    g (fun _ => true) / (8 * R * (3 : ℝ)^(3*D)) ≤ 𝔼 x, g x := by
  let F := ((univ : Finset (Support m)).erase ∅).filter fun I => a I ≠ 0
  have hs (I : Support m) (hi : I ∈ F) : I.Nonempty :=
    nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp hi).1).1
  have hd' (I : Support m) (hi : I ∈ F) : I.card ≤ D := hd I (mem_filter.mp hi).2
  have hr' (i : Fin m) : ((F.filter fun I => i ∈ I).card : ℝ) ≤ R := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hr i)
    intro I hi
    obtain ⟨hI, hii⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _, hii, (mem_filter.mp hI).2⟩
  have he : g = eval (a ∅) F a := by
    ext x
    rw [hpoly, ← add_sum_erase _ _ (mem_univ ∅)]
    simp only [eval, chi_empty, mul_one, F, sum_filter]
    congr 1
    apply sum_congr rfl
    intro I _
    by_cases hi : a I = 0 <;> simp [hi]
  rw [he] at hg ⊢
  exact gradient hR hs hd' hr' hg

end
end Tuza.Gradient
