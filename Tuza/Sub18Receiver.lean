import Tuza.Sub18Local
import Tuza.ScarceSeries

/-! # The explicit 80-unit receiver with one incoming C4 request -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests
namespace ScarceTable
variable (Y : C.ScarceTable) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (d : C.scarceSites) (hr : Y.rate d = .C4) {K : C.BlockKit}
    {T : Edges V} {e k : Sym2 V} {σ : C.B → Fin 3}

/-- Keep the side crossing in both branches. On tails keep the first
crossing too. The exceptional request is handled by the joint purchase. -/
def keepC4 (d : C.scarceSites) : C.MarkBuy := fun b _ c =>
  if b then crossingPay (Y.second d) c
  else crossingPay (Y.second d) c ∪ crossingPay (Y.first d) c

theorem keep_bound :
    C.MarkBound (Y.keepC4 d) (fun b σ c => (Y.keepC4 d b σ c).card) 8 1 := by
  refine (MarkBound.exact_size (d := 2) ?_).relax (by decide) le_rfl
  intro σ
  exact (Cut.Reads.same (Y.second d)).by_one _ fun c t he => by
    cases ht : Cut.same t (Y.second d) <;> simp [keepC4,crossingPay,he,ht]

include h in
theorem keep_price : C.tallyWeight (fun b σ c => (Y.keepC4 d b σ c).card) ≤ 80 := by
  have ht := (Y.face d).active h
  have hb : (𝔼 c, ((crossingPay (Y.second d) c ∪ crossingPay (Y.first d) c).card : ℚ)) ≤
      (𝔼 c, ((crossingPay (Y.second d) c).card : ℚ)) +
        𝔼 c, ((crossingPay (Y.first d) c).card : ℚ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  have hh : markBill (C := C) (Y.keepC4 d) ≤ 80 := by
    simp only [markBill,keepC4,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
    linarith only [hb,crossing_mean ht.1,crossing_mean ht.2.1]
  rw [C.tally_exact]
  exact_mod_cast hh

include hr
theorem geometryC4 :
    4 ≤ (C.exteriorOptions (Y.second d)).card ∧ C.fullTriangles (Y.last d) = ∅ := by
  have R := Y.row d
  rw [hr] at R
  cases R with
  | C4 hg hm => exact ⟨hg,hm⟩

include h hi
theorem keep_miss (I : C.Incidence d.val T e k) (hn : ¬K.secured b σ c T)
    (hd : Disjoint T (Y.keepC4 d b σ c)) :
    b = true ∧ e = Y.first d ∧ C.BasicKey e k := by
  let A := Y.face d
  obtain ⟨hg,hm⟩ := Y.geometryC4 d hr
  have he := I.2.2.1
  rw [A.face h,mem_insert,mem_insert,mem_singleton] at he
  rcases he with he|he|he
  · subst e
    cases b
    · exact False.elim (disjoint_left.mp hd I.demand_mem
        (by simp [keepC4,crossingPay,(I.unpaid hn).1]))
    exact ⟨rfl,rfl,(I.at_outer h.feasible hn).1.resolve_right
      (fun hb => A.C_no_base h hi (by omega) hb.2)⟩
  · subst e
    exact False.elim (disjoint_left.mp hd I.demand_mem
      (by cases b <;> simp [keepC4,crossingPay,(I.unpaid hn).1]))
  subst e
  exact False.elim (notMem_empty _ (hm ▸ I.full))

end ScarceTable

end
end Tuza.ColorPlan

