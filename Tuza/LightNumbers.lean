import Tuza.SharedTicketsBatch

/-! # A quarter-unit rebate for light uses without reciprocal tickets -/
namespace Tuza.Credits

theorem light_upper (z m b : ℕ) :
    collective z 0 m b ≤ 58 - 22 * halfPow z := by
  have hu : U 0 m b ≤ 36 := by
    have h : N 0 = 1 := by decide +kernel
    unfold U
    rw [h]
    linarith only [mul_nonneg (halfPow_nonneg b) (N_nonneg (0+m))]
  unfold collective
  linarith only [mul_le_mul_of_nonneg_left hu (halfPow_nonneg z)]

theorem light_free (z i m b : ℕ) (hi : 1 ≤ i) (hb : 1 ≤ b) :
    collective (z+i) 0 m b + 1/4 * b ≤ 14 + 14 * z + 28 * i + C 0 m b := by
  have hu := light_upper (z+i) m b
  have hi' : (1:ℚ) ≤ i := by exact_mod_cast hi
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  unfold C
  push_cast
  by_cases hs : z+i = 1
  · rw [hs,show halfPow 1 = 1/2 by decide +kernel] at hu
    rw [hs]
    linarith only [hu,hi',hb',Nat.cast_nonneg (α := ℚ) z,Nat.cast_nonneg (α := ℚ) m]
  have hz : (2:ℚ) ≤ z+i := by exact_mod_cast (show 2 ≤ z+i by omega)
  linarith only [hu,hz,hi',hb',halfPow_nonneg (z+i),Nat.cast_nonneg (α := ℚ) m]

def lightDrop (z m b : ℕ) : ℚ :=
  if z = 0 then 0 else 58 * halfPow (z+m+b+2)

theorem lightDrop_nonneg (z m b : ℕ) : 0 ≤ lightDrop z m b := by
  unfold lightDrop
  split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (halfPow_nonneg _)

set_option maxHeartbeats 800000 in
theorem light_only (z m b : ℕ) (hb : 1 ≤ b) :
    collective z 0 m b - lightDrop z m b + 1/4 * b ≤ 14 + 14 * z + C 0 m b := by
  have hu := light_upper z m b
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hh := lightDrop_nonneg z m b
  by_cases hz : 3 ≤ z
  · have hz' : (3:ℚ) ≤ z := by exact_mod_cast hz
    unfold C
    push_cast
    linarith only [hu,hh,hz',hb',halfPow_nonneg z,Nat.cast_nonneg (α := ℚ) m]
  have hg : collective z 0 m b ≤ 36 + 14 * z := by
    rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with rfl|rfl|rfl <;>
      norm_num [halfPow] at hu ⊢ <;> linarith only [hu]
  by_cases hm : 4 ≤ m
  · have hm' : (4:ℚ) ≤ m := by exact_mod_cast hm
    unfold C
    push_cast
    linarith only [hg,hh,hm',hb']
  by_cases hB : 4 ≤ b
  · have hB' : (4:ℚ) ≤ b := by exact_mod_cast hB
    unfold C
    push_cast
    linarith only [hg,hh,hB',Nat.cast_nonneg (α := ℚ) m]
  have h : ∀ z : Fin 3, ∀ m b : Fin 4, 1 ≤ b.val →
      collective z 0 m b - lightDrop z m b + 1/4 * (b.val : ℚ) ≤
        14 + 14 * (z.val : ℚ) + C 0 m b := by decide +kernel
  exact h ⟨z,by omega⟩ ⟨m,by omega⟩ ⟨b,by omega⟩ hb

end Tuza.Credits
