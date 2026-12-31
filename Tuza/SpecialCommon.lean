import Tuza.SpecialApart

/-! # Choosing three tips at the common extra vertex (§7.1) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q : PageGroup (Sym2 V)}
    {x y z u v w a b l m t q n : V} {r s k : Sym2 V}

namespace Twin
variable (D : C.Twin P Q u v w x y z a b z)
include D

/-- No tip at the common vertex is an endpoint of the opposite closing. -/
theorem common_tip (h : IsOptimal (triangles G) F)
    (hl : l = x ∨ l = y) (X : C.OpenTip l z t r) : Off t a b z := by
  have hn (hm : t = a ∨ t = b) : False := by
    obtain ⟨_,hk⟩ := X.classed
    rw [D.through_extra h hl hm X,Sym2.eq_swap] at hk
    have he : s(t,z) ∈ tri a b z := by rw [book_sides]; rcases hm with rfl|rfl <;> simp
    exact C.tag_out h.feasible hk (IsFeasible.single_sub (C.single_ordinary D.right.single) he)
  exact ⟨fun he => hn (.inl he),fun he => hn (.inr he),(tri_distinct X.triangle).2.1.symm⟩

theorem common_disjoint (h : IsOptimal (triangles G) F)
    (hl : l = x ∨ l = y) (hm : m = a ∨ m = b)
    (X : C.OpenTip l z t r) (Y : C.OpenTip m z q s) (hne : t ≠ q) :
    Disjoint (tri l z t) (tri m z q) := by
  have h₁ := D.common_tip h hl X
  have h₂ := D.flip.common_tip h hm Y
  have h₃ := D.corners h.feasible hl hm
  have h₄ := tri_distinct X.triangle
  have h₅ := tri_distinct Y.triangle
  simp only [Off] at h₁ h₂
  simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
    Sym2.eq_iff]
  grind only

theorem common_three (h : IsOptimal (triangles G) F)
    (X : C.OpenTip x z t r) (Y : C.OpenTip y z q s) (Z : C.HasBasicTip a z n)
    (hne : t ≠ q) (ht : t ≠ n) (hq : q ≠ n) (hs : C.Separate r s) : False := by
  obtain ⟨k,hk⟩ := Z
  have hzw := (D.right.toClosingSite.base_outside h.feasible).2.2.symm
  have hzu := (D.left.toClosingSite.base_outside h.feasible).2.2.symm
  exact D.three h ⟨.inl rfl,X,fun he => False.elim (hzw he)⟩
    ⟨.inr rfl,Y,fun he => False.elim (hzw he)⟩
    ⟨.inl rfl,hk.openTip,fun he => False.elim (hzu he)⟩ hne
    (D.common_disjoint h (.inl rfl) (.inl rfl) X hk.openTip ht)
    (D.common_disjoint h (.inr rfl) (.inl rfl) Y hk.openTip hq)
    hs (Separate.of_out hk.2.1).flip (Separate.of_out hk.2.1).flip

/-- The three-list selection at a common extra vertex. If an initial
choice collides, its two tips lie on the two long basic lists, and a
third tip from either demand on the left completes the exchange. -/
theorem common_narrow (h : IsOptimal (triangles G) F) (L : C.SpecialLists x y z)
    (R : C.SpecialLists a b z) : ¬ Three (C.JoinedTip x y z) := by
  intro wide
  have hy : ∃ q, C.OpenOption y z q := by
    obtain ⟨t,r,ht,_⟩ := L.right_flex h.feasible s(x,z)
    exact ⟨t,r,ht⟩
  have use {t q n} (X : C.HasBasicTip x z t) (Y : C.OpenOption y z q)
      (Z : C.HasBasicTip a z n) (hne : t ≠ q) (ht : t ≠ n) (hq : q ≠ n) : False := by
    obtain ⟨r,hr⟩ := X
    obtain ⟨s,hs⟩ := Y
    exact D.common_three h hr.openTip hs Z hne ht hq (.of_out hr.2.1)
  obtain ⟨q,hq⟩ := hy
  obtain ⟨t,ht,htq⟩ := L.first.avoid q
  obtain ⟨n,hn,hnq⟩ := R.first.avoid q
  by_cases htn : t = n
  case neg => exact use ht hq hn htq htn hnq.symm
  subst n
  obtain ⟨m,hm,hmt⟩ := L.first.avoid t
  by_cases hmq : m = q
  case neg => exact use hm hq hn hmq hmt htq.symm
  subst m
  obtain ⟨n,hn',hnt⟩ := R.first.avoid t
  by_cases hnq' : n = q
  case neg => exact use ht hq hn' htq hnt.symm (Ne.symm hnq')
  subst n
  obtain ⟨a',ha,hat,haq⟩ := wide.avoid t q
  rcases ha with ⟨r,hr⟩|hy'
  · obtain ⟨s,hs⟩ := hm.transfer hq h D.left.single
    exact D.common_three h hr hs.openTip hn haq hat htq.symm (Separate.of_out hs.2.1).flip
  exact use ht hy' hn' hat.symm htq haq

end Twin
end Tuza.ColorPlan
