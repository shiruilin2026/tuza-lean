import Tuza.ScarceEasy

/-! # Price of type X, with permission restricted to dispensable incidences -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits (halfPow)

def homeDuty (C : ColorPlan G F) (S Q : Finset (Sym2 V)) : Duty V :=
  fun _ T k => ¬C.Dispensable S T ∨ k ∈ Q

theorem shared_small (C : ColorPlan G F) (f k l : Sym2 V) :
    (C.sharedKeys f k l).card ≤ 2 :=
  (card_le_card (show C.sharedKeys f k l ⊆ {k,l} from inter_subset_right)).trans card_le_two

namespace SplitBases
variable (A : C.SplitBases S f g m k l)
include h hi A

theorem retained_iff (I : C.Incidence S T f p) (H : C.BasicKey f p) :
    ¬C.Dispensable S T ↔ p ∈ C.sharedKeys f k l := by
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp (I.basic H)
  obtain rfl := C.tag_exterior hr (I.key_of_red h.feasible (by simp) (.inl hr))
  simp only [A.dispense_iff h hi ha ht hr,sharedKeys,mem_inter,mem_insert,mem_singleton,
    C.mem_basicKeys,H,true_and]
  tauto

omit A h hi in
private theorem no_extra_price {u : ℕ} (hu : u ≤ 2) {v : ℚ} (hb : v + u ≤ 4) :
    36 * (1 - halfPow u) + 27/4 * v ≤ 81/2 := by
  interval_cases u <;> (norm_num [halfPow] at hb ⊢; linarith only [hb])

theorem no_extra (K : C.BlockKit) (hn : ∀ T ∈ C.basicTriangles f, ¬ C.Dispensable S T) :
    K.WeakPlan S f allDuty 86 := by
  have hu := C.shared_small f k l
  have B := (C.shared_outer f k l).bid h.feasible K S (A.toScarce.active h).1
    le_rfl (hu.trans (by decide))
  refine A.toScarce.sides h B (K.ordinary_tail h hi A.single) ?_ ?_ ?_
  · exact fun _ _ _ I H _ => (A.retained_iff h hi I H).mp (hn _ (I.basic H))
  · exact fun _ _ _ _ H => False.elim (A.no_base h hi H.2)
  have hh : C.sideCount g m + (C.sharedKeys f k l).card ≤ 4 := by
    unfold sideCount
    exact_mod_cast A.four h hi
  linarith only [no_extra_price hu hh]

theorem no_outer (K : C.BlockKit) (hg : C.exteriorOptions g = ∅)
    (hm : C.exteriorOptions m = ∅) : K.WeakPlan S f allDuty 86 := by
  by_cases hn : ∀ T ∈ C.basicTriangles f, ¬ C.Dispensable S T
  · exact A.no_extra h hi K hn
  push Not at hn
  obtain ⟨T,hT,hD⟩ := hn
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp hT
  obtain ⟨hrk,hrl⟩ := (A.dispense_iff h hi ha ht hr).mp hD
  have H := A.closed_tail h hi ⟨hr,a,ha,ht⟩ hrk hrl K hg hm
  exact A.toScarce.sides h (K.cross_bid S (A.toScarce.active h).1)
    (A.toScarce.with_sides h H) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (by norm_num [sideCount,hg,hm])

/-- The net price remains ≤86 after paying for every request on the long demand. -/
theorem plan (K : C.BlockKit) {Q : Finset (Sym2 V)} (hQ : Q ⊆ C.basicKeys f) :
    K.WeakPlan S f (C.homeDuty S Q) (86 + 39/4 * Q.card) := by
  have ht : K.WeakPlan S f allDuty 86 →
      K.WeakPlan S f (C.homeDuty S Q) (86 + 39/4 * Q.card) :=
    fun H => H.restrict (by exact le_add_of_nonneg_right (by positivity))
      (fun _ _ _ _ _ _ => trivial)
  by_cases hn : ∀ T ∈ C.basicTriangles f, ¬ C.Dispensable S T
  · exact ht (A.no_extra h hi K hn)
  by_cases hb : 1 ≤ (C.exteriorOptions g).card + (C.exteriorOptions m).card
  case neg =>
    exact ht (A.no_outer h hi K (card_eq_zero.mp (by omega)) (card_eq_zero.mp (by omega)))
  push Not at hn
  obtain ⟨T,hT,hD⟩ := hn
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_basicTriangles.mp hT
  obtain ⟨hrk,hrl⟩ := (A.dispense_iff h hi ha ht hr).mp hD
  obtain ⟨q,H,hq⟩ := A.side_price h hi ⟨hr,a,ha,ht⟩ hrk hrl K Q.card hb
  have B := (C.shared_outer f k l).incoming ((C.basic_outer f).mono hQ)
    h.feasible K S (A.toScarce.active h).1 (C.shared_small f k l) (39/4)
  refine A.toScarce.sides h B (A.toScarce.with_sides h H) ?_ ?_ ?_
  · intro π T p I W H
    exact mem_union.mpr (H.imp_left (A.retained_iff h hi I W).mp)
  · exact fun _ _ _ _ H => False.elim (A.no_base h hi H.2)
  unfold sideCount
  linarith only [hq]

end SplitBases

end
end Tuza.ColorPlan

