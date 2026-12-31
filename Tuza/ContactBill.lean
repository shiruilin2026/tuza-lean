import Tuza.InitialPrices
import Tuza.LocalFunding

/-! # A comparison from contact payments

A fixed choice of all randomness other than the vertex colors suffices
after the weighted sum has been bounded. Keep counts before taking the
union. In particular no cancellation is needed between unrelated buyers.
-/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O J : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {e f r : Sym2 V} {T E P : Edges V} {c : V → Bool}

namespace ColorPlan
variable {K : C.BlockKit}

/-- Both branches after fixing auxiliary choices. Book payments from
the block rule are already included in the initial purchase. -/
structure Corrections (K : C.BlockKit) where
  pairs : C.B → Fin 3
  edges : Bool → (V → Bool) → Edges V
  count : Bool → (V → Bool) → ℝ
  covers : ∀ b c, K.protectsAll b pairs c (edges b c)
  pays : ∀ b c, ((edges b c).card : ℝ) ≤ count b c

namespace Corrections
variable (A : Corrections K)

def weight : ℝ :=
  72 * (𝔼 c, A.count true c) + 44 * (𝔼 c, A.count false c)

def purchases (E : Edges V) (b : Bool) (c : V → Bool) :=
  K.initial E b A.pairs c ∪ A.edges b c

def outlay (E : Edges V) (b : Bool) (c : V → Bool) : ℝ :=
  (K.initial E b A.pairs c).card + A.count b c

theorem outlay_bound (E : Edges V) (b : Bool) (c : V → Bool) :
    ((A.purchases E b c).card : ℝ) ≤ A.outlay E b c := by
  have h := (Nat.cast_le (α := ℝ)).mpr (card_union_le (K.initial E b A.pairs c) (A.edges b c))
  rw [Nat.cast_add] at h
  exact h.trans (add_le_add le_rfl (A.pays b c))

end Corrections
end ColorPlan

namespace NormalBlocks
variable (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
   (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
   (K : C.BlockKit) {σ : C.B → Fin 3}
include N hb

variable (M : C.SpecialBooks J) (A : ColorPlan.Corrections K)
include hm M

theorem correction_cover (b : Bool) (c : V → Bool) :
    IsCover (triangles G) (A.purchases (bases J) b c) := by
  cases b
  · exact N.protected_tails hb hm K (A.covers false c) _
  exact N.protected_heads K (A.covers true c) M

def correction_bill (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    {K : C.BlockKit} (M : C.SpecialBooks J) (A : ColorPlan.Corrections K)
    (b : Bool) (_i : Fin 1) (x : Signs.Cube (Fintype.card V)) : PaidCover (triangles G) :=
  ⟨A.purchases (bases J) b (Cut.color x),N.correction_cover hb hm K M A b _,
    A.outlay (bases J) b (Cut.color x),A.outlay_bound _ _ _⟩

theorem mean_correction (b : Bool) :
    meanBill (a := 0) (N.correction_bill hb hm M A b) =
    (𝔼 c, ((K.initial (bases J) b A.pairs c).card : ℝ)) + (𝔼 c, A.count b c) := by
  have he : (𝔼 x : Signs.Cube (Fintype.card V), A.outlay (bases J) b (Cut.color x)) =
      𝔼 c, A.outlay (bases J) b c :=
    Fintype.expect_equiv ((Fintype.equivFin V).symm.arrowCongr (Equiv.refl Bool)) _ _
      fun _ => rfl
  simp only [meanBill,correction_bill,Fintype.expect_const,he]
  simp only [ColorPlan.Corrections.outlay,expect_add_distrib]

theorem weighted_correction :
    72 * meanBill (a := 0) (N.correction_bill hb hm M A true) +
    44 * meanBill (a := 0) (N.correction_bill hb hm M A false) ≤
      348 * ((books (B ∪ O)).card : ℝ) + 174 * singleCount (B ∪ O) -
        58 * C.release.card - 44 * (inputless G O B).card + (A.weight - 36 * J.card) := by
  rw [N.mean_correction hb hm K M A,N.mean_correction hb hm K M A]
  have hh := N.heads_initial hb K (M.compulsory N.optimal.feasible) A.pairs
  rw [M.card_bases N.optimal.feasible] at hh
  unfold ColorPlan.Corrections.weight
  linarith only [hh,N.tails_initial hb K (bases J) A.pairs]

end NormalBlocks
end
end Tuza
