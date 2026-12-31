import Tuza.RegularPriority
import Tuza.RegularBits

/-! # Finite priorities for a simultaneous split of heads (§11) -/
namespace Tuza.Credits.Priority
open Finset
open scoped BigOperators Classical
noncomputable section
variable {E : Type*} [DecidableEq E] [Fintype E] {e f : E}

def wins (π : Equiv.Perm E) (e : E) (A : Finset E) := earlier π e A = ∅

omit [DecidableEq E] in
theorem wins_sum (π : Equiv.Perm E) (A : Finset E) (hn : A.Nonempty) :
    ∑ e ∈ A, bit (wins π e A) = 1 := by
  obtain ⟨e,he,hm⟩ := exists_min_image A (key π) hn
  have hw : wins π e A := eq_empty_of_forall_notMem fun f hf =>
    (not_lt.mpr (hm f (mem_filter.mp hf).1)) (mem_filter.mp hf).2
  rw [sum_eq_single_of_mem e he]
  · simp [hw]
  intro f hf hne
  have hl := (hm f hf).lt_of_ne (fun h => hne (key_injective π h.symm))
  have hw' : ¬ wins π f A := ne_empty_of_mem (show e ∈ earlier π f A from mem_filter.mpr ⟨he,hl⟩)
  simp [hw']

theorem wins_mean (A : Finset E) (he : e ∉ A) :
    (𝔼 π : Equiv.Perm E, bit (wins π e A)) = 1 / ((A.card : ℚ) + 1) := by
  let B := insert e A
  have hB : B.card = A.card + 1 := card_insert_of_notMem he
  have hd : e ∈ B := mem_insert_self _ _
  have eq (f) (hf : f ∈ B) :
      (𝔼 π : Equiv.Perm E, bit (wins π f B)) =
        𝔼 π : Equiv.Perm E, bit (wins π e A) := by
    symm
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap e f))
    intro π
    have hh : earlier π e B = earlier π e A := by
      unfold earlier B
      rw [filter_insert,ite_eq_right (lt_irrefl _)]
    unfold wins
    rw [← hh,← card_eq_zero,← card_eq_zero,swap_earlier hd hf π]
    rfl
  have hs := sum_congr (s₁ := B) (s₂ := B) rfl eq
  rw [← expect_sum_comm,sum_const,nsmul_eq_mul,hB,Nat.cast_add,Nat.cast_one] at hs
  simp_rw [wins_sum _ B ⟨e,hd⟩,Fintype.expect_const] at hs
  exact (eq_div_iff (by positivity : (A.card : ℚ) + 1 ≠ 0)).mpr (by rw [mul_comm,← hs])

theorem wins_pair (hne : e ≠ f) :
    (𝔼 π : Equiv.Perm E, bit (key π e < key π f)) = 1/2 := by
  have hh := wins_mean ({f} : Finset E) (e := e) (by simpa)
  have he (π : Equiv.Perm E) : wins π e {f} ↔ key π e < key π f := by
    have hl : key π e ≠ key π f := fun h => hne (key_injective π h)
    simp [wins,earlier,filter_singleton]
    grind
  norm_num [he] at hh ⊢
  exact hh

end
end Tuza.Credits.Priority
