import Tuza.DoubleShort

/-! # Two short additions and two long permissions (§15)

Independent requests use one draw per incidence. A shared priority
permutation is also allowed, via the rank bound on two comparisons.
-/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open Tuza.Credits.Priority

def grantTake (f p q : Sym2 V) (P Q : Prop) (c : V → Bool) :=
  if longTake f (twoPermits p q P Q) c then ({f} : Finset _) else ∅

omit [Fintype V] in
theorem grantTake_covers (P Q : Prop) (c : V → Bool) :
    (¬P ∧ act f p c ∨ ¬Q ∧ act f q c) → f ∈ grantTake f p q P Q c := by
  intro hh
  have hn := (twoPermits_want (e := f) (p := p) (q := q) P Q c).mpr hh
  simp [grantTake,hn]

theorem grantTake_point (hf : IsFeasible (triangles G) F) (he : f ∈ G.edgeSet)
    (D : C.Trial f p) (H : C.Trial f q) (P Q : Prop) :
    (𝔼 c, ((grantTake f p q P Q c).card : ℚ)) ≤ 1/2 - ((1 + bit P)/2)*((1 + bit Q)/2)/2 := by
  refine le_trans ?_ (twoPermits_bound hf he D H P Q)
  apply expect_le_expect
  intro c _
  by_cases hh : longTake f (twoPermits p q P Q) c <;> simp [grantTake,hh]

def grantFloor (paid : Bool) : ℚ := if paid then 1 else 1/2

def grantFee (paid : Bool) : ℚ := if paid then 5 else 0

theorem grantTake_price {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (hf : IsFeasible (triangles G) F) (he : f ∈ G.edgeSet)
    (D : C.Trial f p) (H : C.Trial f q)
    (P : I → Prop) (Q : J → Prop) (b₁ b₂ : Bool)
    (hP : grantFloor b₁ ≤ 𝔼 i, bit (P i)) (hQ : grantFloor b₂ ≤ 𝔼 j, bit (Q j)) :
    72 * (𝔼 i, 𝔼 j, 𝔼 c, ((grantTake f p q (P i) (Q j) c).card : ℚ)) +
      grantFee b₁ + grantFee b₂ ≤ 63/4 := by
  have h₀ := expect_le_expect (s := univ) fun i _ => expect_le_expect (s := univ) fun j _ =>
    grantTake_point hf he D H (P i) (Q j)
  simp only [expect_sub_distrib,Fintype.expect_const,← expect_div,← mul_expect,
    ← expect_mul,expect_add_distrib] at h₀
  have h₁ : (1 + grantFloor b₁)/2 ≤ (1 + 𝔼 i, bit (P i))/2 := by linarith
  have h₂ : (1 + grantFloor b₂)/2 ≤ (1 + 𝔼 j, bit (Q j))/2 := by linarith
  have hm := mul_le_mul h₁ h₂ (by cases b₂ <;> norm_num [grantFloor])
    (le_trans (by cases b₁ <;> norm_num [grantFloor]) h₁)
  cases b₁ <;> cases b₂ <;> norm_num [grantFloor,grantFee] at hm ⊢ <;> linarith only [hm,h₀]

theorem grantTake_priority (hf : IsFeasible (triangles G) F) (he : f ∈ G.edgeSet)
    (D : C.Trial f p) (H : C.Trial f q) (hp : f ≠ p) (hq : f ≠ q) (hn : p ≠ q) :
    72 * (𝔼 π : Equiv.Perm (Sym2 V), 𝔼 c,
      ((grantTake f p q (key π f < key π p) (key π f < key π q) c).card : ℚ)) ≤ 15 := by
  have ht : C.Tests f {p,q} := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hh
    · exact D
    exact (mem_singleton.mp hh).symm ▸ H
  have h₁ (π : Equiv.Perm (Sym2 V)) :
      twoPermits p q (key π f < key π p) (key π f < key π q) = earlier π f {p,q} := by
    have h₂ : key π f ≠ key π p := fun he => hp (key_injective π he)
    have h₃ : key π f ≠ key π q := fun he => hq (key_injective π he)
    ext e
    simp only [twoPermits,earlier,mem_union,mem_filter,mem_insert,mem_singleton]
    split <;> split <;> simp only [mem_singleton,notMem_empty] <;> grind only
  refine le_trans ?_ (joint_priority hf he ht (by simp [hp,hq]) (card_pair hn))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply expect_le_expect
  intro π _
  apply expect_le_expect
  intro c _
  by_cases hh : longTake f (earlier π f {p,q}) c <;> simp [grantTake,h₁,hh]

theorem double_bill {tail heads extra : ℚ} (ht : tail ≤ 77/4) (hh : heads ≤ 63/4)
    (hex : extra ≤ 10) (ha : {e,a,r} ∈ triangles G) :
    22 + tail + 72 * mass (act e a) + extra + heads ≤ 85 := by
  rw [Tuza.Requests.activation ha]
  linarith

end
end Tuza.ColorPlan
