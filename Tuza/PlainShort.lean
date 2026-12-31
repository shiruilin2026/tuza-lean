import Tuza.SharedExcess
import Tuza.ConsentLocal

/-! # Paying for the single itself when it has no attached book -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}



theorem plain_four (A : C.PatternO (X.entry i) T) :
    X.LocalMarkClaim P K D L i 87 := by
  obtain ⟨B,hb,ht,hc⟩ := A.local_pay (fun _ => noneAllowed (ContactIndex V))
    (u := -11/2) (by rw [units_none]; norm_num)
  apply X.local_claim_page P K D L
  suffices H : X.LocalContributes P D i 87 21 1 from
    (X.page_constant_local P D L H).relax le_rfl le_rfl (by norm_num)
  refine LocalContributes.of_size (Q := X.noRequests) (B := B) ?_ ?_ ?_
  · rw [X.no_orders,zero_add]
    exact ((Rat.cast_le (K := ℝ)).mpr hb).trans (by norm_num)
  · intro K b σ c s W g k J _ hn hd
    exact False.elim (hc K b σ c s W g k J hn hd).2
  intro s
  exact ((ht s).map Finset.card).mono (by decide)

include h in
theorem plain_short (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hf : C.baseTriangles f = ∅)
    (B : C.Primary f p r) : X.LocalMarkClaim P K D L i 87 := by
  let Y : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (noneAllowed (ContactIndex V)) b s ∧ act f p c) f
  let U := Tuza.Requests.long (ContactIndex V) e
  let W : SplitPurchase V := fun b s c => U b s c ∪ Y b s c
  apply X.local_claim_page P K D L
  suffices H : X.LocalContributes P D i 87 21 1 from
    (X.page_constant_local P D L H).relax le_rfl le_rfl (by norm_num)
  refine LocalContributes.of_size (Q := X.noRequests) (B := W) ?_ ?_ ?_
  · have hy : Tuza.Requests.bill Y = 29 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,units_none,Tuza.Requests.activation B.triangle]
      norm_num
    have hu : Tuza.Requests.bill U = 58 :=
      long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
    have hw : Tuza.Requests.bill W ≤ 87 := by
      unfold W
      linarith only [hy,hu,bill_union U Y]
    rw [X.no_orders,zero_add]
    exact ((Rat.cast_le (K := ℝ)).mpr hw).trans (by norm_num)
  · intro K b σ c s R a k I hd hn ha
    obtain ⟨hU,hY⟩ := disjoint_union_right.mp ha
    rcases A.location h I.2.2.1 with rfl|rfl|rfl
    · exact False.elim (disjoint_left.mp hU I.demand_mem (mem_buy (I.unpaid hn).1))
    · have ht : R ∈ C.basicTriangles a := by
        by_contra ht
        obtain ⟨_,_,_,J,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
        exact notMem_empty _ (hf ▸ J.member)
      obtain rfl := A.short_basic B ht
      have hact := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.second)
        B.trial.blue
      exact False.elim (disjoint_left.mp hY (by simp : a ∈ _)
        (mem_buy ⟨fun h => h,hact⟩))
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  intro s
  have hY : Cut.Reads 4 (Y true s) :=
    buy_local ((act_local f p).map (fun A => denied (noneAllowed (ContactIndex V)) true s ∧ A)) f
  exact (((long_local _ e s).pair hY (· ∪ ·)).map Finset.card).mono (by decide)

end
end Tuza.ColorPlan.RegularIndex

