import Tuza.Credits
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Perm

/-! # Finite random priorities in the regular cut

Only relative order matters. Give all edges a uniformly random
permutation, restrict to a demand and its neighbors, and average the
probability that every earlier neighbor is noncrossing.
-/
namespace Tuza.Credits.Priority
open Finset
open scoped BigOperators
noncomputable section
variable {E : Type*} [DecidableEq E] [Fintype E]

def key (π : Equiv.Perm E) (e : E) := Fintype.equivFin E (π e)

omit [DecidableEq E] in
theorem key_injective (π : Equiv.Perm E) : Function.Injective (key π) :=
  (Fintype.equivFin E).injective.comp π.injective

def earlier (π : Equiv.Perm E) (e : E) (A : Finset E) :=
  A.filter fun f => key π f < key π e

theorem rank_sum (π : Equiv.Perm E) (A : Finset E) :
    ∑ e ∈ A, halfPow (earlier π e A).card = 2 * (1 - halfPow A.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ha
    · norm_num [halfPow]
    obtain ⟨e,he,hm⟩ := exists_min_image A (key π) ha
    have h0 : earlier π e A = ∅ := eq_empty_of_forall_notMem
      fun f hf => (not_lt.mpr (hm f (mem_filter.mp hf).1)) (mem_filter.mp hf).2
    have step (f) (hf : f ∈ A.erase e) :
        halfPow (earlier π f A).card = halfPow (earlier π f (A.erase e)).card / 2 := by
      obtain ⟨hne,hf⟩ := mem_erase.mp hf
      have hlt := (hm f hf).lt_of_ne (fun heq => hne (key_injective π heq.symm))
      have hh : e ∈ earlier π f A := mem_filter.mpr ⟨he,hlt⟩
      unfold earlier at hh ⊢
      rw [← halfPow_succ,filter_erase,card_erase_add_one hh]
    have h₁ := ih (A.erase e) (erase_ssubset he)
    rw [← add_sum_erase A _ he,h0,sum_congr rfl step]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,h₁]
    rw [← card_erase_add_one he,halfPow_succ,card_empty,show halfPow 0 = 1 by simp [halfPow]]
    ring

theorem swap_earlier {e f : E} {A : Finset E} (he : e ∈ A) (hf : f ∈ A)
    (π : Equiv.Perm E) :
    (earlier π e A).card = (earlier (π * Equiv.swap e f) f A).card := by
  have hs (x) (hx : x ∈ A) : Equiv.swap e f x ∈ A := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine card_bij' (fun x _ => Equiv.swap e f x) (fun x _ => Equiv.swap e f x)
    ?_ ?_ (fun x _ => Equiv.swap_apply_self _ _ _) (fun x _ => Equiv.swap_apply_self _ _ _)
  · intro x hx
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs x hx,by simpa only [key,Equiv.Perm.mul_apply,Equiv.swap_apply_self,
      Equiv.swap_apply_right] using hl⟩
  intro x hx
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs x hx,by simpa only [key,Equiv.Perm.mul_apply,
    Equiv.swap_apply_right] using hl⟩

theorem rank_mean {e : E} (A : Finset E) (he : e ∉ A) :
    (𝔼 π : Equiv.Perm E, halfPow (earlier π e A).card) = 2 * phi A.card := by
  let B := insert e A
  have hB : B.card = A.card + 1 := card_insert_of_notMem he
  have eq (f) (hf : f ∈ B) :
      (𝔼 π : Equiv.Perm E, halfPow (earlier π f B).card) =
        𝔼 π : Equiv.Perm E, halfPow (earlier π e A).card := by
    symm
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap e f))
    intro π
    have hh : earlier π e B = earlier π e A := by
      unfold earlier B
      rw [filter_insert,ite_eq_right (lt_irrefl _)]
    apply congrArg halfPow
    rw [← hh]
    exact swap_earlier (mem_insert_self _ _) hf π
  have hs := sum_congr (s₁ := B) rfl eq
  rw [← expect_sum_comm,sum_const,nsmul_eq_mul,hB] at hs
  simp only [rank_sum,Fintype.expect_const,hB,Nat.cast_add,Nat.cast_one] at hs
  unfold phi
  rw [← mul_div_assoc,eq_div_iff (by positivity),mul_comm]
  exact hs.symm

end
end Tuza.Credits.Priority
