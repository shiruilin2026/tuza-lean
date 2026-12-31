import Tuza.FineOrdinary
/-! # A heads promise at the short basic contact -/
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

theorem fine_marked (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : SinglePartner F (X.entry i) {f,p,r})
    (hn : ¬ ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F)
    : X.HeadPaid K P D L true i (163/2) := by
  let T₀ : Edges V := {f,p,r}
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i T₀ true
  let Y : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (X.promiseGate D true i T₀) b s ∧ act f p c) f
  have hq : X.totalOrders P Q + (Tuza.Requests.bill Y : ℝ) ≤ 18 := by
    have hh : Tuza.Requests.bill Y + X.designationFee i T₀ true ≤ 18 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,Tuza.Requests.activation B.triangle]
      have hg := X.promise_gain D true i T₀
      have hf : 0 ≤ X.designationFee i T₀ true := by unfold designationFee; split <;> norm_num
      simp only [↓reduceIte] at hg
      split_ifs at hg <;> linarith only [hg,hf]
    have hv := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at hv
    linarith only [hQ,hv]
  obtain ⟨Z,hz,hZ⟩ := X.short_reserve h K A hb hn
  let V' : C.MarkBuy := fun _ _ => longCross e
  let F' : C.MarkBuy := fun b σ c => V' b σ c ∪ Z b σ c
  let W (s : Draw (ContactIndex V)) : C.MarkBuy := fun b σ c => F' b σ c ∪ Y b s c
  refine ⟨TicketSite.nil C A.single,fun _ => Q,fun _ => W,?_,?_,
    fun j => False.elim (notMem_empty _ j.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr
      (TicketSite.nil C A.single).net_le)).trans ?_
    have he := h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)
    have hn' : markBill (C := C) F' ≤ 58 + 11/2 := by
      refine (MarkBuy.union_bound V' Z).trans (add_le_add ?_ hz)
      exact (longCross_bill C he).le
    have hu := expect_le_expect (s := univ) fun s _ =>
      MarkBuy.union_bound (C := C) F' (fun b _ c => Y b s c)
    rw [expect_add_distrib,Fintype.expect_const,mark_splits (C := C)] at hu
    have hu' := (Rat.cast_le (K := ℝ)).mpr (hu.trans (add_le_add hn' le_rfl))
    push_cast at hu'
    unfold ClaimCost
    rw [Fintype.expect_const,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    unfold W
    linarith only [hu',hq]
  intro w b σ c s T a k I hd hu hh
  have hW : Disjoint T (F' b σ c) := hh.mono_right subset_union_left
  rcases A.location h I.2.2.1 with rfl|rfl|rfl
  · have hm : a ∈ T := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    have hx : crossing a c := (I.unpaid hu).1
    exact False.elim (disjoint_left.mp hW hm (mem_union_left _ (by simp [V',longCross,hx])))
  · by_cases ht : T ∈ C.basicTriangles a
    · obtain rfl := A.short_basic B ht
      have hy : X.promiseGate D true i {a,p,r} b s := by
        by_contra hn'
        have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.second) B.trial.blue
        exact disjoint_left.mp hh (by simp : a ∈ _) (mem_union_right _ (mem_buy ⟨hn',ha⟩))
      exact (X.promise_use h D L true (w := w) I hp B.open_triad (hF b (.inl rfl))
        hy).imp_right (fun ht => ht.imp_right Or.inr)
    obtain ⟨_,_,_,J,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨I.full,ht⟩)
    exact False.elim (hZ b σ c _ J.member hu (hW.mono_right subset_union_right))
  exact False.elim (notMem_empty T (hg ▸ I.full))

end
end Tuza.ColorPlan.RegularIndex

