import Tuza.LinkedRegular
import Tuza.RegularBits

/-! # Joint activation of the two linked additions (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits
open scoped BigOperators Classical

/-- A third vertex with the same color as the common endpoint of
the demands activates exactly when that edge is exterior. -/
def twoSavingsEvent {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} (S : Finset V) (u v x y z : V) (c : V → Bool) :=
  c u ≠ c x ∧ c v ≠ c x ∧ c y ≠ c z ∧
    ∀ a ∈ S, (c a = c x ↔ s(x,a) ∈ extended G F)

theorem savings_chance {L : Finset V}
    (hn : [u,v,x,y,z].Nodup) (hd : ∀ a ∈ L, a ∉ [u,v,x,y,z]) (hc : L.card ≤ 3) :
    (1/64 : ℚ) ≤ 𝔼 c : V → Bool, bit (twoSavingsEvent (G := G) (F := F) L u v x y z c) := by
  let A := L.filter fun a => s(x,a) ∈ extended G F
  let B := L.filter fun a => s(x,a) ∉ extended G F
  have hA : A.card + B.card = L.card := card_filter_add_card_filter_not (fun a => s(x,a) ∈ extended G F)
  have hb {i j : V} (hij : i = y ∧ j = z ∨ i = z ∧ j = y) :
      halfPow 7 ≤ 𝔼 c : V → Bool, bit (twoSavingsEvent (G := G) (F := F) L u v x y z c ∧
        c i = c x) := by
    apply Colors.align_bound (A := insert x (insert i A)) (B := insert u (insert v (insert j B)))
    · exact insert_nonempty ..
    · have hØ : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
        (mem_filter.mp hb).2 (mem_filter.mp ha).2
      have ha : ∀ a ∈ A, a ∉ [u,v,x,y,z] := fun _ h => hd _ (mem_filter.mp h).1
      have hc : ∀ b ∈ B, b ∉ [u,v,x,y,z] := fun _ h => hd _ (mem_filter.mp h).1
      simp at hn ha hc
      apply disjoint_left.mpr
      intro a haa hbb
      simp only [mem_insert] at haa hbb
      have h₁ : a ∈ A → a ∈ B → False := fun h => disjoint_left.mp hØ h
      specialize ha a
      specialize hc a
      grind only
    · have h₁ := card_insert_le x (insert i A)
      have h₂ := card_insert_le i A
      have h₃ := card_insert_le u (insert v (insert j B))
      have h₄ := card_insert_le v (insert j B)
      have h₅ := card_insert_le j B
      omega
    rintro c ⟨b,h₁,h₂⟩
    simp only [forall_mem_insert] at h₁ h₂
    have hij' : c y ≠ c z := by rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [h₁.2.1,h₂.2.2.1]
    refine ⟨⟨by simp [h₂.1,h₁.1],by simp [h₂.2.1,h₁.1],hij',?_⟩,h₁.2.1.trans h₁.1.symm⟩
    intro a ha
    by_cases H : s(x,a) ∈ extended G F
    · exact iff_of_true ((h₁.2.2 a (mem_filter.mpr ⟨ha,H⟩)).trans h₁.1.symm) H
    exact iff_of_false (by simp [h₁.1,h₂.2.2.2 a (mem_filter.mpr ⟨ha,H⟩)]) H
  have h₁ := hb (i := y) (j := z) (.inl ⟨rfl,rfl⟩)
  have h₂ := hb (i := z) (j := y) (.inr ⟨rfl,rfl⟩)
  refine le_trans (by decide +kernel : (1/64 : ℚ) ≤ halfPow 7 + halfPow 7) ?_
  refine (add_le_add h₁ h₂).trans ?_
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro c _
  by_cases H : twoSavingsEvent (G := G) (F := F) L u v x y z c
  · have hne := H.2.2.1
    by_cases he : c y = c x
    · have hn : c z ≠ c x := fun hh => hne (he.trans hh.symm)
      simp [bit,H,he,hn]
    simp [bit,H,he]; split <;> norm_num
  simp [bit,H]

end Tuza.ColorPlan
