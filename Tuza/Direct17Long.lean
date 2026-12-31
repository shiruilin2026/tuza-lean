import Tuza.Direct17Fair
import Tuza.ThirdGrant

/-! ## §17. The retained contact, if present, is unique -/
namespace Tuza.ColorPlan.RegularIndex.Direct17
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p b d t r k e l : Sym2 V}
    {u v' x z : V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {X : C.RegularIndex} {i : Fin (singleCount F)} (K : C.BlockKit)


def special (C : ColorPlan G F) (f t : Sym2 V) :=
  (C.basicTriangles f).filter (fun T => t ∈ T ∧ t ∉ extended G F)

def works (gates : Head16 V) (debit : Edges V → ℚ) (p : ℚ) (T : Edges V) :=
  (debit T ≤ 0 ∧ chance16 (gates T) ≤ 1/2) ∨ (debit T ≤ p ∧ ∀ w s, ¬gates T w s)

def which (C : ColorPlan G F) (f t : Sym2 V) (I : Finset (Edges V)) (gates : Head16 V) :
    Head16 V := fun T w s => T ∈ I ∨ T ∈ special C f t ∧ gates T w s

theorem weaken {q q' : ℚ} {a b : Head16 V} (H : Bill C f a q)
    (hh : ∀ T w s, b T w s → a T w s) (hp : q ≤ q') : Bill C f b q' := by
  obtain ⟨Y,hY,hu,hy,hc⟩ := H
  exact ⟨Y,hY,hu.trans (Rat.cast_le.mpr hp),hy,
    fun w s K σ c T ht => hc w s K σ c T (hh T w s ht)⟩

variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t) (I : Finset (Edges V))
    (gates : Head16 V) (debit : Edges V → ℚ)

include h hi A H J in
theorem long17 (spoke : Bool) (hh : I ⊆ C.basicTriangles f)
    (hw : ∀ T ∈ special C f t, works gates debit (if spoke then 0 else 5) T) :
    Bill C f (which C f t I gates) ((if spoke then 51/4 else 55/4) +
      39/4 * I.card - ∑ T ∈ special C f t, debit T) := by
  have hc : (special C f t).card ≤ 1 := (A.shared_lists h hi H J).2.2.2.2.2.2
  by_cases hz : special C f t = ∅
  · apply weaken (pure h I A.first A.single hh)
    · simp [which,hz]
    rw [hz,sum_empty]; cases spoke <;> norm_num
  obtain ⟨T,ht⟩ := card_eq_one.mp (show (special C f t).card = 1 by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
    omega)
  have hm : T ∈ special C f t := ht.symm ▸ mem_singleton_self _
  rw [ht,sum_singleton]
  rcases hw T hm with ⟨hd,hg⟩|⟨hd,hg⟩
  · apply weaken (fair h I A.first A.single hh (mem_filter.mp hm).1 (gates T) hg)
    · intro R w s
      simp only [which,ht,mem_singleton]
      rintro (hr|⟨rfl,hr⟩)
      · exact .inl hr
      exact .inr ⟨rfl,hr⟩
    cases spoke <;> norm_num <;> linarith
  apply weaken (pure h I A.first A.single hh)
  · intro R w s
    simp only [which,ht,mem_singleton]
    rintro (hr|⟨rfl,hr⟩)
    · exact hr
    exact (hg w s hr).elim
  cases spoke <;> norm_num at hd ⊢ <;> linarith

end
end Tuza.ColorPlan.RegularIndex.Direct17
