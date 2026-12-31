import Tuza.KeptGroup

/-! # The common basic contact at a scarce single and a two-spoke fan -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {a₀ : ScarceRate}

theorem Scarce.many_priority (A : C.Scarce S e f g) (hb : 2 ≤ (C.exteriorOptions f).card) :
    C.FanPriority S e := by
  have ht : Two (C.ExteriorOption f) := by
    simpa only [Two,one_lt_card_iff,mem_exteriorOptions] using (show 1 < (C.exteriorOptions f).card from hb)
  obtain ⟨k,l,hk,hl,hn⟩ := ht
  exact .double A.second A.fg.symm ⟨k,l,hk.2,hl.2,hn⟩

theorem PriceRow.priority_off (A : C.Scarce S e f g) (H : C.PriceRow S e f g a₀)
    (hn : a₀ ≠ .direct) : C.FanPriority S e := by
  cases H with
  | direct _ => contradiction
  | split _ _ B => exact .both A.second A.last A.fg.symm A.fm.symm A.gm B.left B.right
  | B hc _ => exact A.many_priority hc.ge
  | C3 hc _ => exact A.many_priority (by omega)
  | C4 hc _ => exact A.many_priority (by omega)
  | L _ _ _ B => exact .double A.second A.fg.symm B.two
  | P _ _ _ B _ _ =>
    obtain ⟨f,hf,g,hg,hfe,hge,hfg,k,hk,hl⟩ := B.options
    exact .both hf hg hfe hge hfg hk.2 hl.2

namespace ScarceTable
variable (Y : C.ScarceTable)

def freeTests (i : C.scarceSites) : Finset (Sym2 V) :=
  if Y.rate i = .direct then C.basicKeys (Y.first i) else ∅

theorem free_subset (i) : Y.freeTests i ⊆ C.basicKeys (Y.first i) := by
  unfold freeTests
  split <;> simp

theorem free_zero : Y.revenue Y.freeTests = 0 := by
  apply sum_eq_zero
  intro i _
  cases he : Y.rate i <;> norm_num [freeTests,he,ScarceRate.incoming]

include h in
theorem omitted_priority (i : C.scarceSites) (J : C.PriorityJoin i.val T (Y.first i) f r)
    (hn : r ∉ Y.freeTests i) : C.FanPriority i.val (Y.first i) := by
  apply (Y.row i).priority_off (Y.face i)
  intro he
  exact hn (by rw [freeTests,ite_eq_left he]; exact C.mem_basicKeys.mpr (J.basic h.feasible))

end ScarceTable
end
end Tuza.ColorPlan
