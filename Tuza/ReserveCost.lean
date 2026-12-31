import Tuza.ReserveBits

/-! # One additional mark can be paid on a third of the choices (§9) -/
namespace Tuza.Cut
open Finset Sym2 Credits
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {a b u v t : V}
  {G : SimpleGraph V} {S : Finset V}

theorem third {P : Fin 3 → Prop} (h : ∃ i, P i) :
    1/3 ≤ 𝔼 i, bit (P i) := by
  obtain ⟨i,hi⟩ := h
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [hi] using (single_le_sum (f := fun i => bit (P i))
    (fun i _ => bit_nonneg _) (mem_univ i))

/-- No further mark, or one with a fresh activation bit. In the latter
case an inactive mark requires nothing and an active mark needs at
least one successful choice of opposite edges. -/
theorem few_marks {Ω : Type*} [Fintype Ω] [Nonempty Ω] (he : G.Adj a b) (ha : a ≠ u) (hb : b ≠ u)
    (want : Bool → Bool → Bool) (hn : S.card ≤ 3)
    (h₁ : a ∉ S) (h₂ : b ∉ S) (h₃ : u ∉ S) (h₄ : t ∉ S)
    (P : (V → Bool) → Ω → Prop)
    (hs : (∀ c, safe a b u t S want c → ∀ i, P c i) ∨
      (∃ v w, v ∉ S ∧ v ≠ a ∧ v ≠ b ∧ v ≠ u ∧ v ≠ t ∧ v ≠ w ∧
       ∀ c, safe a b u t S want c → (c v ≠ c w → ∀ i, P c i) ∧ 1/3 ≤ 𝔼 i, bit (P c i))) :
    1/12 ≤ 𝔼 c, 𝔼 i, bit (P c i) := by
  let E := safe a b u t S want
  have h := safe_mean he ha hb want hn h₁ h₂ h₃ h₄
  change 1/8 ≤ 𝔼 c, bit (E c) at h
  rcases hs with H|⟨v,w,hv,va,vb,vu,vt,vw,H⟩
  · refine le_trans (le_trans (by norm_num : (1:ℚ)/12 ≤ 1/8) h) (expect_le_expect ?_)
    intro c _
    exact le_expect univ_nonempty fun i _ => bit_le (fun e => H c e i)
  have pair (c) : 4/3 * bit (E c) ≤
      (𝔼 i, bit (P c i)) + (𝔼 i, bit (P (switchOn {v} c) i)) := by
    by_cases hc : E c
    · have hd : E (switchOn {v} c) := by
        refine ⟨?_,?_⟩
        · simpa [off,switchOn,va.symm,vb.symm,vu.symm] using hc.1
        have eq : S.filter (fun i => switchOn {v} c i = switchOn {v} c t) =
            S.filter (fun i => c i = c t) := by
          apply filter_congr
          intro i hi
          simp [switchOn,ne_of_mem_of_not_mem hi hv,vt.symm]
        unfold few
        rw [eq]
        exact hc.2
      have all (d : V → Bool) (hd' : E d) (hne : d v ≠ d w) :
          (𝔼 i, bit (P d i)) = 1 := by simp [((H d hd').1 hne)]
      rw [bit_yes hc]
      by_cases h₀ : c v = c w
      · have hd' : switchOn {v} c v ≠ switchOn {v} c w := by simp [switchOn,vw.symm,h₀]
        rw [all _ hd hd']
        linarith only [(H c hc).2]
      · rw [all _ hc h₀]
        linarith only [(H _ hd).2]
    rw [bit_no hc,mul_zero]
    exact add_nonneg (expect_nonneg fun _ _ => bit_nonneg _)
      (expect_nonneg fun _ _ => bit_nonneg _)
  have q := switch_mean {v} (fun c => 4/3 * bit (E c)) (fun c => 𝔼 i, bit (P c i)) pair
  rw [← mul_expect] at q
  linarith

end
end Tuza.Cut
