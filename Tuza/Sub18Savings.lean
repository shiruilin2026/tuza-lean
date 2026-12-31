import Tuza.ShortRequests
import Tuza.LocalRestricted
import Tuza.LocalMarkCount

/-! # The 4.5 and 9 unit savings with the original retained purchases -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} 
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open Tuza.Requests
namespace Substitution
variable {o x y : V} {e f p : Sym2 V} {side : Bool}
    (h : IsOptimal (triangles G) F) (D : C.ShortMixed o x a y e f p)
    (L : Light C o x z side) (hz : z ≠ a)

def saved (z y : V) : ℚ := if z = y then 9 else 9/2

theorem granted (s : Draw Unit) (b : Bool) :
    Policy.fullHead.granted b (s ()) ↔ b = true := by
  cases b
  · simp [Policy.granted,Policy.fullHead,Policy.portion]
  exact ⟨fun _ => rfl,fun _ => (s ()).isLt⟩

include h D L hz
theorem savings (U : Tuza.Requests.Purchase Unit V) (hu : z = y → keep U a x y) :
    ∃ W : Tuza.Requests.Purchase Unit V, bill W ≤ 56 - saved z y ∧
      (∀ s, Cut.Reads 8 (fun c => (W true s c).card)) ∧
      ∀ b s c, Duties (U b s c ∪ W b s c) o x a z e f p side b c (b = true) := by
  by_cases hy : z = y
  · subst z
    refine ⟨revised o x a y e f side U .fullHead (),?_,
      revised_size _ _ _ _ _ _ _ _ _ _,?_⟩
    · have hb := revised_bill h.feasible D L U 72 (by decide) ()
      norm_num [saved,Policy.fullHead] at hb ⊢
      exact hb
    intro b s c
    rw [← granted s]
    exact (revised_hits h D L U (hu rfl) 72 (by decide) () b s c).1
  obtain ⟨q,hq,hq'⟩ := D.common
  refine ⟨merged o x a z e f q f side .fullHead (),?_,
    fun s => (merged_local _ _ _ _ _ _ _ _ _ _ _ s).map Finset.card,?_⟩
  · have hb := merged_bill h.feasible D L hz q f (.portion 72) ()
    rw [heads_saving h.feasible D L hz hy] at hb
    norm_num [saved,hy,Policy.fullHead,Policy.portion,Policy.weight] at hb ⊢
    exact hb
  intro b s c
  rw [← granted s]
  exact (merged_hits hq hq' (by simp : f ∈ ({e,f,p} : Finset _))
    .fullHead () b s c).add _

end Substitution

end
end Tuza.ColorPlan

