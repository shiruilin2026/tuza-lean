import Tuza.DuoNoBook
import Tuza.LocalPageEstimate
import Tuza.MultiplePool

/-! # A local page bill with an unrestricted long list and one short basic contact -/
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

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V)
include h hi

theorem short_basic_local (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hf : C.baseTriangles f = ∅)
    (B : C.Primary f p r) (hp : SinglePartner F (X.entry i) {f,p,r})
    (hc : X.Cleared ∅ i {f,p,r}) :
    X.LocalPageBill P D L i 76 6 1 := by
  let T : Edges V := {f,p,r}
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  let Y : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (X.poolGate D i T) b s ∧ act f p c) f
  let U := Tuza.Requests.long (ContactIndex V) e
  let W : SplitPurchase V := fun b s c => U b s c ∪ Y b s c
  refine ⟨fun _ => 76,by simp,fun w => LocalOnBill.of_size (Q := Q) (B := W) ?_ ?_ ?_⟩
  · have hy : Tuza.Requests.bill Y + X.designationFee i T true ≤ 18 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,Tuza.Requests.activation B.triangle]
      have hf' : 0 ≤ X.designationFee i T true := by unfold designationFee; split <;> norm_num
      linarith only [X.pool_gain D i T,hf']
    have hu : Tuza.Requests.bill U = 58 :=
      long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first))
    have hw : Tuza.Requests.bill W + X.designationFee i T true ≤ 76 := by
      unfold W
      linarith only [hy,hu,bill_union U Y]
    have hw' := (Rat.cast_le (K := ℝ)).mpr hw
    push_cast at hw'
    linarith only [hw',hQ]
  · intro K b σ c s R a k I hd hn ha
    obtain ⟨hU,hY⟩ := disjoint_union_right.mp ha
    rcases A.location h I.2.2.1 with rfl|rfl|rfl
    · exact False.elim (disjoint_left.mp hU I.demand_mem (mem_buy (I.unpaid hn).1))
    · have ht : R ∈ C.basicTriangles a := by
        by_contra ht
        obtain ⟨_,_,_,J,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
        exact notMem_empty _ (hf ▸ J.member)
      obtain rfl := A.short_basic B ht
      refine ⟨hT b (.inl rfl),X.both_right h D L hp hc I hd ?_⟩
      by_contra hh
      have hact := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.second)
        B.trial.blue
      exact disjoint_left.mp hY (by simp : a ∈ _) (mem_buy ⟨hh,hact⟩)
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  intro s
  have hY : Cut.Reads 4 (Y true s) :=
    buy_local ((act_local f p).map (fun A => denied (X.poolGate D i T) true s ∧ A)) f
  exact ((long_local _ e s).pair hY (· ∪ ·)).map Finset.card

theorem no_book_local (hn : ∀ f d, ¬ ExtendedBook G f d) (hu : i ∈ X.pagePending) :
    X.LocalPageBill P D L i 76 6 1 := by
  obtain ⟨_,_,_,_,_,A,hg,B,hp⟩ := X.no_book_short h hi hn hu
  exact X.short_basic_local h hi P D L A hg
    (eq_empty_of_forall_notMem (fun _ H => no_book_base h hn A.single A.second H))
    B hp (by_contra fun hE => no_book_wait h hi hn (X.needs_opposite h hE))

end RegularIndex
end
end Tuza.ColorPlan
