import Tuza.Unified18Receipts

/-! # Protecting all long demands of the selected D′ singles on both branches -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut Tuza.Requests
namespace PrimeBatch
variable (E : C.PrimeBatch J) (h : IsOptimal (triangles G) F)
    {T : Edges V} {e k : Sym2 V} {K : C.BlockKit} {σ : C.B → Fin 3}

def buyLong (i : J) : C.MarkBuy := fun _ _ => longCross (E.long i)
def countLong (i : J) : C.MarkTally := fun b σ c => (E.buyLong i b σ c).card
def longs : C.MarkBuy := MarkBuy.pack E.buyLong
def longTally : C.MarkTally := fun b σ c => ∑ i, E.countLong i b σ c

omit [Fintype J] in
theorem one_long (i : J) : C.MarkBound (E.buyLong i) (E.countLong i) 21 1 := by
  refine (MarkBound.exact_size (d := 2) ?_).relax (by decide) le_rfl
  intro σ
  exact (Cut.Reads.same (E.long i)).by_one _ fun c t hh => by
    cases ht : Cut.same t (E.long i) <;> simp [buyLong,longCross,crossing,hh,ht]

theorem long_bound : C.MarkBound E.longs E.longTally 21 (Fintype.card J) := by
  unfold longs longTally
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
    MarkBound.pack (N := fun _ => 1) E.one_long

include h in
theorem long_cost : C.tallyWeight E.longTally = 58 * Fintype.card J := by
  have hh (i) : C.tallyWeight (E.countLong i) = 58 := by
    have he := h.feasible.occupied_edges (IsFeasible.single_sub (E.rule i).single (E.rule i).long)
    unfold countLong
    rw [C.tally_exact]
    unfold buyLong
    rw [longCross_bill C he]
    norm_num
  unfold longTally
  rw [C.tally_sum E.countLong]
  simp [hh,mul_comm]

theorem long_or_short (i : J) (I : C.Incidence (E.single i) T e k)
    (hn : ¬K.secured b σ c T) (hd : Disjoint T (E.longs b σ c)) :
    T = E.request i ∨ T = E.contact i := by
  apply ((E.rule i).complete I).resolve_left
  intro he
  have hc : crossing e c := (I.unpaid hn).1
  apply disjoint_left.mp hd I.demand_mem
  refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
  rw [he] at hc ⊢
  simp [buyLong,longCross,hc]

end PrimeBatch

end
end Tuza.ColorPlan

