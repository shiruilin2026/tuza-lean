import Tuza.TicketPairCover

/-! # Joint ticket estimate in the request ledger

The pre-existing purchases may depend on the branch, the entire
request draw and the cut. The reciprocal substitution is confined
to heads. On tails the entire prior account is kept.
-/
namespace Tuza.ColorPlan.Register
open Finset Sym2 Tickets Tuza.Requests
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (R : C.Register) (h : IsOptimal (triangles G) F)
    (hu : R.Unique) (A : RequestEdges I V) (ha : ∀ s c, R.remove c ⊆ A true s c)

def revised (b : Bool) (s : Draw I) (c : V → Bool) : Finset (Sym2 V) :=
  if b then R.substitute (A true s c) c else A false s c ∪ R.edges false c

omit [Fintype I] [DecidableEq I] in
theorem base_kept (i : C.release) (b : Bool) (s : Draw I) (c : V → Bool) :
    (R.portfolio i).edges b c ⊆ R.revised A b s c := by
  intro e he
  have hm : e ∈ R.edges b c := mem_biUnion.mpr ⟨_,mem_univ i,he⟩
  cases b <;> exact mem_union_right _ hm

theorem ledger (A : RequestEdges I V) : bill A =
    𝔼 s, (72 * (𝔼 c, ((A true s c).card : ℚ)) +
      44 * (𝔼 c, ((A false s c).card : ℚ))) := by
  unfold bill price
  rw [branches (fun b => 𝔼 s, 𝔼 c, ((A b s c).card : ℚ)),
    expect_add_distrib,← mul_expect,← mul_expect]

include h hu ha

theorem revised_cost :
    bill (R.revised A) + R.individuals ≤ bill A + 14 * C.release.card + R.charge := by
  have hb (s : Draw I) : (𝔼 c, ((R.revised A false s c).card : ℚ)) ≤
      (𝔼 c, ((A false s c).card : ℚ)) + (𝔼 c, ((R.edges false c).card : ℚ)) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    simp only [revised,Bool.false_eq_true,↓reduceIte]
    exact_mod_cast card_union_le _ _
  have hs (s : Draw I) :
      72 * (𝔼 c, ((R.revised A true s c).card : ℚ)) +
        44 * (𝔼 c, ((R.revised A false s c).card : ℚ)) + R.individuals ≤
      72 * (𝔼 c, ((A true s c).card : ℚ)) +
        44 * (𝔼 c, ((A false s c).card : ℚ)) + 14 * C.release.card + R.charge := by
    have hh := R.substitute_budget h hu (A true s) (ha s)
    rw [show R.revised A true s = fun c => R.substitute (A true s c) c from rfl]
    linarith only [hh,hb s]
  rw [ledger,ledger]
  simpa only [expect_add_distrib,Fintype.expect_const] using
    (expect_le_expect (s := univ) fun s _ => hs s)

/-- The individual purchases and a possible collective contribution
from their partners can now be merged with all base purchases. -/
theorem settle (B : RequestEdges I V) {q : ℚ} (hb : bill B ≤ R.individuals + q) :
    bill (fun b s c => R.revised A b s c ∪ B b s c) ≤
      bill A + 14 * C.release.card + R.charge + q := by
  exact (bill_union _ _).trans (by linarith only [hb,R.revised_cost h hu A ha])

end
end Tuza.ColorPlan.Register
