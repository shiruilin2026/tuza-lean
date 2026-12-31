import Tuza.WeakEntries

/-! # Covering two overlapping unchanged pairs at the reduced price -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit)
variable {p q d t : Sym2 V}

def commonBuy (e f p g d q r : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if act e f c ∧ act g d c ∧ ¬act e p c ∧ ¬act g q c then {r}
  else (if act e f c ∨ act e p c then {e} else ∅) ∪
       (if act g d c ∨ act g q c then {g} else ∅)

namespace TwoEntries
variable (A : C.TwoEntries e f p r k) (B : C.TwoEntries g d q r l)

include A B in
theorem cover {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (ht : (e ∈ C.blue ∧ T ∈ C.basicTriangles e) ∨ (g ∈ C.blue ∧ T ∈ C.basicTriangles g))
    (hn : ¬K.secured b σ c T) : ¬Disjoint T (commonBuy e f p g d q r c) := by
  apply not_disjoint_iff.mpr
  unfold commonBuy
  split
  · rename_i hh
    refine ⟨r,?_,by simp⟩
    rcases ht with ⟨he,ht⟩|⟨hg,ht⟩
    · rw [((A.activated he ht hn).resolve_right (fun h => hh.2.2.1 h.2)).1]; simp
    rw [((B.activated hg ht hn).resolve_right (fun h => hh.2.2.2 h.2)).1]; simp
  rcases ht with ⟨he,ht⟩|⟨hg,ht⟩
  · refine ⟨e,?_,mem_union_left _ ?_⟩
    · rw [A.list,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp
    rcases A.activated he ht hn with ⟨_,ha⟩|⟨_,ha⟩ <;> simp [ha]
  refine ⟨g,?_,mem_union_right _ ?_⟩
  · rw [B.list,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp
  rcases B.activated hg ht hn with ⟨_,ha⟩|⟨_,ha⟩ <;> simp [ha]

include A B h in
theorem price (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S) (hne : e ≠ g) :
    116 * (𝔼 c, ((commonBuy e f p g d q r c).card : ℚ)) ≤ 667/8 := by
  have H := common_pair_discount h hs he hg hne A.first B.first A.second B.second
    (C := C) (.inl ⟨A.outer,rfl⟩) (.inl ⟨A.extra,rfl⟩) (.inl ⟨B.extra,rfl⟩) A.diff B.diff
  have H' : (𝔼 c, ((commonBuy e f p g d q r c).card : ℚ)) ≤
      mass (fun c => act e f c ∨ act e p c) + mass (fun c => act g d c ∨ act g q c) -
        mass (fun c => act e f c ∧ act g d c ∧ ¬act e p c ∧ ¬act g q c) := by
    unfold mass
    rw [← expect_add_distrib,← expect_sub_distrib]
    apply expect_le_expect
    intro c _
    unfold commonBuy
    split
    · rename_i hh
      norm_num [bit,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]
    rename_i hh
    simp only [bit,ite_eq_right hh,sub_zero]
    split_ifs <;> simp
    norm_num
    all_goals exact_mod_cast (card_le_two : ({e,g} : Finset _).card ≤ 2)
  linarith only [H,H',A.mass_bound h.feasible,B.mass_bound h.feasible]

end TwoEntries

end
end Tuza.ColorPlan
