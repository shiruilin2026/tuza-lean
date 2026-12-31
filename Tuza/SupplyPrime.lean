import Tuza.SupplyRequests

/-! # Paying only for the remaining basic contact at a shared base -/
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




include h hi

theorem prime_covered (A : C.PrimeRule (X.entry i) T W e f t) :
    X.Assisted K P D L (releasedEdges C) i 76 := by
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp A.primary
  let T : Edges V := {f,p,r}
  obtain ⟨Q,hQ,hT⟩ := X.designation_order h hi P i T true
  let Y : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (X.outerGate D i T) b s ∧ act f p c) f
  let Z := Tuza.Requests.long (ContactIndex V) e
  let R := TicketSite.nil C (X.entry_single i)
  refine ⟨R,fun _ => Q,fun _ s b _ c => Z b s c ∪ Y b s c,?_,?_,
    fun a => False.elim (notMem_empty _ a.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans ?_
    simp only [R,ClaimCost,Fintype.expect_const,mark_splits,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    have hh : Tuza.Requests.bill Y + X.designationFee i T true ≤ 18 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,Tuza.Requests.activation ht]
      have hf' : 0 ≤ X.designationFee i T true := by unfold designationFee; split <;> norm_num
      linarith only [X.outer_gain D i T,hf']
    have hz : Tuza.Requests.bill Z = 58 :=
      long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.long))
    have hu : Tuza.Requests.bill (fun b s c => Z b s c ∪ Y b s c) +
        X.designationFee i T true ≤ 76 := by linarith only [hh,hz,bill_union Z Y]
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hu'
    linarith only [hu',hQ]
  intro w b σ c s U g k I _ hn ha
  rcases A.complete I with hge|rfl|rfl
  · subst g
    exact False.elim (disjoint_left.mp ha I.demand_mem (mem_union_left _ (mem_buy (I.unpaid hn).1)))
  · have hg : X.outerGate D i T b s := by
      by_contra he
      have ht' := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible A.single A.short)
        (C.nonbase_blue hp)
      exact disjoint_left.mp ha (by simp : f ∈ _) (mem_union_right _ (mem_buy ⟨he,ht'⟩))
    rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I A.partner
        (.inl ⟨⟨hT b (.inl rfl),hg⟩,open_basic A.primary⟩) with ⟨rfl,j,J⟩|H
    · exact (X.assist_opposite (E := releasedEdges C) rfl J).imp_right Or.inl
    exact .inr (.inr (.inr H))
  obtain ⟨_,_,hw,_⟩ := A.light
  exact .inl (.inl (released_hit (mem_exteriorBases.mp hw).1))

end
end Tuza.ColorPlan.RegularIndex
