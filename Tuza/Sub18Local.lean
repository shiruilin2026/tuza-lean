import Tuza.Sub18Savings

/-! # Block-dependent replacements without a random permission coordinate -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open Tuza.Requests
namespace Substitution
variable {o x y : V} {e f p : Sym2 V} {side : Bool}
    (h : IsOptimal (triangles G) F) (Dg : C.ShortMixed o x a y e f p)
    (L : Light C o x z side) (hz : z ≠ a)

def Retained (U : C.MarkBuy) (a x y : V) := ∀ σ c,
  act s(a,y) s(x,y) c → Hits (U true σ c) {s(a,y),s(x,y),s(x,a)}

def cost (z y : V) : ℝ := ((56 - saved z y : ℚ) : ℝ)

omit [Fintype V] in
theorem cost_fresh (hy : z ≠ y) : cost z y = 103 / 2 := by norm_num [cost,saved,hy]
omit [Fintype V] in
theorem cost_same (y : V) : cost y y = 47 := by norm_num [cost,saved]

include h Dg L hz
theorem local_purchase (U : C.MarkBuy) (hu : z = y → Retained U a x y) :
    ∃ W : C.MarkBuy, C.MarkBound W (fun b σ c => (W b σ c).card) 8 1 ∧
      C.tallyWeight (fun b σ c => (W b σ c).card) ≤ cost z y ∧
      ∀ b σ c, Duties (U b σ c ∪ W b σ c) o x a z e f p side b c (b = true) := by
  choose Q hq hl hh using fun σ => savings h Dg L hz (fun b _ c => U b σ c)
    (fun he _ c => hu he σ c)
  choose s hs using fun σ => fixed_draw (Q σ)
  let W : C.MarkBuy := fun b σ c => Q σ b (s σ) c
  refine ⟨W,MarkBound.exact_size (fun σ => hl σ (s σ)),?_,fun b σ c => hh σ b (s σ) c⟩
  have hb (σ) :
      72 * (𝔼 c, ((W true σ c).card : ℝ)) + 44 * (𝔼 c, ((W false σ c).card : ℝ)) ≤ cost z y :=
    (hs σ).trans (Rat.cast_le.mpr (hq σ))
  have ht := expect_le_expect (s := univ) fun σ _ => hb σ
  rw [expect_add_distrib,← mul_expect,← mul_expect,expect_comm,expect_comm _ _ (fun σ c =>
    ((W false σ c).card : ℝ)),Fintype.expect_const] at ht
  exact ht

end Substitution

end
end Tuza.ColorPlan

