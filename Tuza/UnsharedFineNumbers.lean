import Tuza.LightRebate

/-! # Numerical bounds for tickets on heads in an unpaired register -/
namespace Tuza.Credits

set_option maxHeartbeats 1000000 in
theorem fine_only (z m b : ℕ) (hm : 1 ≤ m) :
    collective z 0 m b - lightDrop z m b + 1/4 * b + 29/32 * m ≤
      14 + 14 * z + C 0 m b := by
  have hu := light_upper z m b
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hh := lightDrop_nonneg z m b
  by_cases hz : 3 ≤ z
  · have hz' : (3:ℚ) ≤ z := by exact_mod_cast hz
    unfold C
    push_cast
    linarith only [hu,hh,hz',hm',halfPow_nonneg z,Nat.cast_nonneg (α := ℚ) b]
  have hg : collective z 0 m b ≤ 36 + 14 * z := by
    rcases (show z = 0 ∨ z = 1 ∨ z = 2 by omega) with rfl|rfl|rfl <;>
      norm_num [halfPow] at hu ⊢ <;> linarith only [hu]
  by_cases hb : 3 ≤ b
  · have hb' : (3:ℚ) ≤ b := by exact_mod_cast hb
    unfold C
    push_cast
    linarith only [hg,hh,hm',hb']
  by_cases hM : 6 ≤ m
  · have hM' : (6:ℚ) ≤ m := by exact_mod_cast hM
    unfold C
    push_cast
    linarith only [hg,hh,hM',Nat.cast_nonneg (α := ℚ) b]
  have h : ∀ z : Fin 3, ∀ m : Fin 6, ∀ b : Fin 3, 1 ≤ m.val →
      collective z 0 m b - lightDrop z m b + 1/4 * (b.val : ℚ) + 29/32 * m.val ≤
        14 + 14 * (z.val : ℚ) + C 0 m b := by decide +kernel
  exact h ⟨z,by omega⟩ ⟨m,by omega⟩ ⟨b,by omega⟩ hm

theorem fine_free (z i m b : ℕ) (hi : 1 ≤ i) (hm : 1 ≤ m) :
    collective (z+i) 0 m b + 1/4 * b + 29/32 * m ≤
      14 + 14 * z + 28 * i + C 0 m b := by
  have hu := light_upper (z+i) m b
  have hi' : (1:ℚ) ≤ i := by exact_mod_cast hi
  have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
  by_cases hs : z+i = 1
  · obtain rfl : z = 0 := by omega
    obtain rfl : i = 1 := by omega
    rw [zero_add] at hu ⊢
    by_cases hm₁ : m = 1 ∧ b = 0
    · obtain ⟨rfl,rfl⟩ := hm₁
      decide +kernel
    have hx : (2:ℚ) ≤ m+b := by exact_mod_cast (show 2 ≤ m+b by omega)
    rw [show halfPow 1 = 1/2 by decide +kernel] at hu
    unfold C
    push_cast
    linarith only [hu,hx,Nat.cast_nonneg (α := ℚ) b]
  have hz : (2:ℚ) ≤ z+i := by exact_mod_cast (show 2 ≤ z+i by omega)
  unfold C
  push_cast
  linarith only [hu,hz,hi',hm',halfPow_nonneg (z+i),Nat.cast_nonneg (α := ℚ) b]

end Tuza.Credits
