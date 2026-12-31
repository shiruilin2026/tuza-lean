import Tuza.ScarceXPrice
import Tuza.OpposingBound

/-! # Gross corrections and net prices for the four priority classes

A positive adjustment to the budget is an incoming transfer. A
negative adjustment leaves room for purchases by the neighbors.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits (halfPow boundedNet phi)
variable {Q J : Finset (Sym2 V)}

theorem no_tests_self (H : C.Tests f J) : f ∉ J := by
  intro hh
  obtain ⟨_,r,_,ht⟩ := H f hh
  have hc := triangles_triple G _ ht
  simp at hc
  exact absurd hc (by have := (card_le_two : ({f,r} : Finset _).card ≤ 2); omega)

namespace Scarce
variable (A : C.Scarce S f g m)
include A h

theorem prepay (K : C.BlockKit) (hm : C.fullTriangles m = ∅) :
    K.WeakPlan S f allDuty (80 + 27/4 * (C.exteriorOptions g).card) :=
  A.sides h (K.cross_bid S (A.active h).1) (A.two_cross h K hm)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by simp only [sideCount,empty_options h.feasible hm,card_empty,Nat.cast_zero]; linarith)

theorem B_incoming (K : C.BlockKit) (hg : (C.exteriorOptions g).card = 2)
    (hm : C.fullTriangles m = ∅) : K.WeakPlan S f allDuty (86 + 15/2) :=
  (A.prepay h K hm).restrict (by norm_num [hg]) (fun _ _ _ _ _ _ => trivial)

theorem L_incoming (K : C.BlockKit) (hg : (C.exteriorOptions g).card = 1)
    (hm : C.fullTriangles m = ∅) : K.WeakPlan S f allDuty (86 + 3/4) :=
  (A.prepay h K hm).restrict (by norm_num [hg]) (fun _ _ _ _ _ _ => trivial)

theorem P_incoming (K : C.BlockKit) (hg : C.exteriorOptions g = {k})
    (hm : C.exteriorOptions m = {k}) (hg' : C.fullTriangles g = C.exteriorBases g)
    (hm' : C.fullTriangles m = C.exteriorBases m) :
    K.WeakPlan S f allDuty (86 + 15/2) :=
  A.sides h (K.cross_bid S (A.active h).1) (A.with_sides h (A.tail_P h K hg' hm' hg hm))
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (by norm_num [sideCount,hg,hm])

theorem B_no_spoke (hg : 2 ≤ (C.exteriorOptions g).card) : ¬ C.HasBasicSpoke f := by
  obtain ⟨r,s,hr,hs,hne⟩ := one_lt_card_iff.mp (show 1 < (C.exteriorOptions g).card from hg)
  have ht : Two (C.BaseKey g) :=
    ⟨r,s,(mem_exteriorOptions.mp hr).2,(mem_exteriorOptions.mp hs).2,hne⟩
  rintro ⟨T,hT,b,c,hb,hc,rfl⟩
  exact C.two_base_no_spoke h A.single A.second A.first A.fg.symm ht hT
    (mem_sdiff.mpr ⟨(mem_sdiff.mp hb.nonbase).1,hb.off_ordinary_core⟩) (.inl hc)

include hi

theorem B_priority (K : C.BlockKit) (hg : (C.exteriorOptions g).card = 2)
    (hm : C.fullTriangles m = ∅) (H : C.Tests f J)
    (hk : (C.exteriorOptions f).card + J.card ≤ 3) :
    K.WeakPlan S f (splitDuty f J)
      (86 - (4 * (4 - (C.exteriorOptions f).card - J.card : ℚ) + 2)) := by
  obtain ⟨k,hk'⟩ := card_pos.mp (show 0 < (C.exteriorOptions g).card by omega)
  have hx := A.few_options h hi (mem_exteriorOptions.mp hk').2
  have B := H.priority_bid h.feasible K S (A.active h).1 (no_tests_self H) (by omega)
  have Hf := all_lights A.single A.first (A.B_no_spoke h hg.ge)
  have hg' := A.lights.union Hf
  refine A.assemble h B (A.two_cross h K hm) hg' false
    (.inr (subset_union_left.trans subset_union_left)) (subset_union_right.trans subset_union_left)
    (fun _ _ _ _ _ hh => hh) (fun _ _ _ I ho => .inr (mem_union_right _ (I.option ho))) ?_
  simp only [Bool.false_eq_true,↓reduceIte,sideCount,hg,empty_options h.feasible hm,card_empty,
    Nat.cast_zero,Nat.cast_ofNat]
  linarith only [Credits.priority_B_rank _ _ hx hk]

theorem L_priority (K : C.BlockKit) (hg : (C.exteriorOptions g).card = 1)
    (hm : C.fullTriangles m = ∅) (L : C.PriorityL S f g r)
    (H : C.Tests f J) (hn : J.card ≤ 1) :
    K.WeakPlan S f (splitDuty f J) (86 - 5*4) := by
  have B := H.priority_bid h.feasible K S (A.active h).1 (no_tests_self H) (by omega)
  have hu := C.three_base_exclusion h hi A.single A.second A.first A.fg.symm L.options
  refine A.sides h B (A.two_cross h K hm) (fun _ _ _ _ _ hh => hh)
    (fun _ _ _ _ ho => False.elim (hu ⟨_,ho.2⟩)) ?_
  interval_cases J.card <;> norm_num [sideCount,hg,empty_options h.feasible hm,phi,halfPow]

theorem P_priority (K : C.BlockKit) (hg : C.exteriorOptions g = {k})
    (hm : C.exteriorOptions m = {k}) (hg' : C.fullTriangles g = C.exteriorBases g)
    (hm' : C.fullTriangles m = C.exteriorBases m) :
    K.WeakPlan S f noDuty (86 - 4*4) := by
  have hg₁ := mem_exteriorOptions.mp (show k ∈ C.exteriorOptions g by simp [hg])
  have hm₁ := mem_exteriorOptions.mp (show k ∈ C.exteriorOptions m by simp [hm])
  exact A.sides h (K.no_bid S f) (A.with_sides h (A.tail_P h K hg' hm' hg hm))
    (fun _ _ _ _ _ hh => hh)
    (fun _ _ _ _ ho => False.elim (same_option_no_base h hi A hg₁ hm₁ ho.2))
    (by norm_num [sideCount,hg,hm])

theorem C_no_base (hg : 3 ≤ (C.exteriorOptions g).card) (B : C.BaseKey f k) : False := by
  obtain ⟨a,b,c,ha,hb,hc,h₁,h₂,h₃⟩ := two_lt_card_iff.mp
    (show 2 < (C.exteriorOptions g).card from hg)
  exact C.three_base_exclusion h hi A.single A.second A.first A.fg.symm
    ⟨a,b,c,(mem_exteriorOptions.mp ha).2,(mem_exteriorOptions.mp hb).2,
      (mem_exteriorOptions.mp hc).2,h₁,h₂,h₃⟩ ⟨_,B⟩

theorem C_three (K : C.BlockKit) (hg : (C.exteriorOptions g).card = 3)
    (hm : C.fullTriangles m = ∅) (hQ : Q ⊆ C.basicKeys f) :
    K.WeakPlan S f (redDuty Q) (86 - 3*4 + 39/4 * Q.card) := by
  have B := ((C.basic_outer f).mono hQ).request h.feasible K S (A.active h).1 (39/4)
  refine A.sides h B (A.two_cross h K hm) (fun _ _ _ _ _ hh => hh)
    (fun _ _ _ _ ho => False.elim (A.C_no_base h hi hg.ge ho.2)) ?_
  simp only [sideCount,hg,empty_options h.feasible hm,card_empty,Nat.cast_zero,Nat.cast_ofNat]
  linarith only [Credits.priority_C_three Q.card]

theorem C_big_price (K : C.BlockKit) (hg : 4 ≤ (C.exteriorOptions g).card)
    (hm : C.fullTriangles m = ∅) (hQ : Q ⊆ C.basicKeys f)
    (u : ℚ) (hu : 36 + boundedNet 1 u Q.card ≤ 42) :
    K.WeakPlan S f (redDuty Q) (86 + u * Q.card) := by
  have B := ((C.basic_outer f).mono hQ).request h.feasible K S (A.active h).1 u
  refine A.assemble h B (A.two_cross h K hm) (C.no_lights S) true (.inl rfl) ?_
    (fun _ _ _ _ _ hh => hh)
    (fun _ _ _ _ ho => False.elim (A.C_no_base h hi (by omega) ho.2)) (by simp; linarith only [hu])
  intro T ht
  exact False.elim (notMem_empty _ (hm ▸ base_sub_full h.feasible C m (mem_exteriorBases.mp ht).1))

theorem C_many (K : C.BlockKit) (hg : 4 ≤ (C.exteriorOptions g).card)
    (hm : C.fullTriangles m = ∅) (hQ : Q ⊆ C.basicKeys f) :
    K.WeakPlan S f (redDuty Q) (86 + (if 2 ≤ Q.card then 43/4 else 12) * Q.card) := by
  apply A.C_big_price h hi K hg hm hQ
  split
  · rename_i hq
    linarith only [(Credits.priority_C_many Q.card).2 hq]
  exact (Credits.priority_C_many Q.card).1

end Scarce

end
end Tuza.ColorPlan

