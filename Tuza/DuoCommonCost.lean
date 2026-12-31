import Tuza.DuoCommonBits

/-! # Buying the common option red on its sole activation -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}
open Tuza.Requests
open scoped Classical

namespace DoubleOption

open Credits (bit)

def active (α x u v : V) (p : Sym2 V) := anyAct s(α,x) {p,s(x,u),s(x,v)}

def purchase (α x y u v : V) (p q : Sym2 V) (c : V → Bool) : Edges V :=
  if shared α x y u v p q c then {s(α,u)}
  else if shared α x y v u p q c then {s(α,v)}
  else ((if active α x u v p c then {s(α,x)} else ∅) ∪
    (if active α y u v q c then {s(α,y)} else ∅))

omit [Fintype V] in
theorem saving (α x y u v : V) (p q : Sym2 V) (c : V → Bool) :
    ((purchase α x y u v p q c).card : ℚ) + bit (shared α x y u v p q c) +
      bit (shared α x y v u p q c) ≤ bit (active α x u v p c) + bit (active α y u v q c) := by
  by_cases hu : shared α x y u v p q c
  · have hv : ¬shared α x y v u p q c := fun hv => hu.2.2.2.2.1 hv.2.2.1
    simp [purchase,hu,hv,active,anyAct,hu.2.2.1,hu.2.2.2.1]
  by_cases hv : shared α x y v u p q c
  · simp [purchase,hu,hv,active,anyAct,hv.2.2.1,hv.2.2.2.1]
  simp only [purchase,ite_eq_right hu,ite_eq_right hv]
  refine le_trans (add_le_add_left (add_le_add_left (Nat.cast_le.mpr (card_union_le _ _)) _) _) ?_
  by_cases he : active α x u v p c <;> by_cases hf : active α y u v q c <;>
    norm_num [he,hf,hu,hv]

variable (M : C.DoubleOption α x y u v)
include h M

theorem active_mass (A : C.Primary s(α,x) p r) : mass (active α x u v p) ≤ 7/16 := by
  have hf : C.Tests s(α,x) {p,s(x,u),s(x,v)} := by
    intro a ha
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact A.trial
    · exact Four.option_trial h.feasible M.xu
    exact Four.option_trial h.feasible M.xv
  have hh := demand_rate h.feasible (M.xu.single.rev.adj h.feasible) hf
  have hl := Credits.halfPow_anti (show ({p,s(x,u),s(x,v)} : Finset _).card ≤ 3 from card_le_three)
  rw [show Credits.halfPow 3 = 1/8 by decide +kernel] at hl
  unfold active
  linarith only [hh,hl]

theorem cost (A : C.Primary s(α,x) p r) (B : C.Primary s(α,y) q s) (hn : r ≠ s) :
    72 * (𝔼 c, ((purchase α x y u v p q c).card : ℚ)) ≤ 243/4 := by
  have he : (𝔼 c, ((purchase α x y u v p q c).card : ℚ)) + mass (shared α x y u v p q) +
      mass (shared α x y v u p q) ≤ mass (active α x u v p) + mass (active α y u v q) := by
    unfold mass
    simp only [←expect_add_distrib]
    exact expect_le_expect fun c _ => saving α x y u v p q c
  linarith only [he,M.shared_mass h A B hn,M.flip.shared_mass h A B hn,M.active_mass h A,
    M.swap.active_mass h B]

end DoubleOption
end
end Tuza.ColorPlan
