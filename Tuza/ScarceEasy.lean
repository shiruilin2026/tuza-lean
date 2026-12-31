import Tuza.ScarcePolicy

/-! # Empty lists, short lists and the few-mark branch of §20 -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {D J : Duty V}
open Credits (halfPow)

theorem empty_options (hf : IsFeasible (triangles G) F) (he : C.fullTriangles e = ∅) : C.exteriorOptions e = ∅ := by
  refine eq_empty_of_forall_notMem fun k hk => ?_
  obtain ⟨a,d,ha,ht⟩ := (mem_exteriorOptions.mp hk).triangle
  have hb := (mem_exteriorOptions.mp hk).1
  have hv := ha.blue hf
  exact notMem_empty _ (he ▸ (C.mem_fullTriangles.mpr ⟨ht,a,hv,k,.inl hb,rfl⟩))

namespace Scarce
variable (A : C.Scarce S f g m)
include A h

theorem sides {a q p : ℚ} (B : K.Bid S f J a) (R : K.HomeCost S q)
    (hd : ∀ π T k, C.Incidence S T f k → C.BasicKey f k → D π T k → J π T k)
    (hu : ∀ π T k, C.Incidence S T f k → C.ExteriorOption f k → J π T k)
    (hp : a + 27/4 * C.sideCount g m + q ≤ p) : K.WeakPlan S f D p := by
  exact A.assemble h B R A.lights false (.inr subset_union_left) subset_union_right hd
    (fun π T k I H => .inl (hu π T k I H)) (by simpa using hp)

theorem with_sides {q : ℚ} (R : K.TailCost S {g,m} q) : K.HomeCost S (22+q) := by
  apply ((tail_crossing K S (A.active h).1).union R).home
  rw [singleton_union,A.face h]

theorem two_cross (K : C.BlockKit) (hm : C.fullTriangles m = ∅) : K.HomeCost S 44 := by
  have H := (tail_crossing K S (A.active h).2.1).union (K.tail_empty S hm)
  rw [singleton_union] at H
  norm_num at H
  convert A.with_sides h H using 1
  norm_num

theorem few_plan (K : C.BlockKit) (hg : (C.exteriorOptions g).card = 1)
    (hm : C.fullTriangles m = ∅) (H : C.FewMarks g) : K.WeakPlan S f allDuty 86 := by
  have U := (K.side_few h A hg H).union (K.tail_empty S hm)
  rw [singleton_union] at U
  exact A.sides h (K.cross_bid S (A.active h).1) (A.with_sides h U)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by norm_num [sideCount,hg,empty_options h.feasible hm])

include hi

theorem bare_plan (K : C.BlockKit) (hg : C.exteriorOptions g = ∅)
    (hm : C.exteriorOptions m = ∅) : K.WeakPlan S f allDuty 86 :=
  A.sides h (K.cross_bid S (A.active h).1) (K.ordinary_tail h hi A.single)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by norm_num [sideCount,hg,hm])

theorem zero_plan (K : C.BlockKit) (hf : C.basicTriangles f = ∅)
    (H : (C.exteriorOptions g = ∅ ∧ C.exteriorOptions m = ∅) ∨
      (C.exteriorOptions f = ∅ ∧ (C.exteriorOptions g).card + (C.exteriorOptions m).card ≤ 4)) :
    K.WeakPlan S f allDuty 86 := by
  rcases H with ⟨hg,hm⟩|⟨hg,hm⟩
  · exact A.bare_plan h hi K hg hm
  refine A.sides h (K.no_bid S f) (K.ordinary_tail h hi A.single) ?_ ?_ ?_
  · exact fun _ _ _ I B _ => False.elim (notMem_empty _ (hf ▸ I.basic B))
  · exact fun _ _ _ _ B => False.elim (notMem_empty _ (hg ▸ mem_exteriorOptions.mpr B))
  have hh : C.sideCount g m ≤ 4 := by unfold sideCount; exact_mod_cast hm
  linarith only [hh]

theorem short_plan (K : C.BlockKit) (hg : (C.exteriorOptions g).card = 1)
    (hm : C.exteriorOptions m = ∅)
    (hl : (C.basicTriangles f).card + (C.exteriorOptions f).card ≤ 4) :
    K.WeakPlan S f allDuty 86 := by
  rw [← C.card_basicKeys A.single A.first] at hl
  have B := ((C.basic_outer f).union (C.options_outer f)).bid h.feasible K S
    (A.active h).1 ((card_union_le _ _).trans hl) (by decide)
  exact A.sides h B (K.ordinary_tail h hi A.single)
    (fun _ _ _ _ H _ => mem_union_left _ (C.mem_basicKeys.mpr H))
    (fun _ _ _ _ H => mem_union_right _ (mem_exteriorOptions.mpr H))
    (by norm_num [sideCount,hg,hm,halfPow])

end Scarce

end
end Tuza.ColorPlan

