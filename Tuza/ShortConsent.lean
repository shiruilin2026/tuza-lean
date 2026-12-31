import Tuza.ScarceOrdinaryTail
import Tuza.ThirdDirect
import Tuza.ClaimPrice

/-! # One basic short contact with a single partner, allowing a marked addition -/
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

theorem outer_cost (i : Fin (singleCount F)) (T : Edges V) :
    (116 - units (X.outerGate D i T))/4 + X.designationFee i T true ≤ 18 := by
  have hf : 0 ≤ X.designationFee i T true := by unfold designationFee; split <;> norm_num
  linarith only [X.outer_gain D i T,hf]

include h hi

theorem basic_order (B : C.Primary f p r) (hf : f ∈ X.entry i) :
    ∃ (Q : X.Orders) (Y : SplitPurchase V), X.totalOrders P Q + (Tuza.Requests.bill Y : ℝ) ≤ 18 ∧
      ∀ (K : C.BlockKit) b σ c s, ¬K.secured b σ c {f,p,r} → Disjoint {f,p,r} (Y b s c) →
        X.outerConsent D i Q {f,p,r} b s := by
  let T : Edges V := {f,p,r}
  obtain ⟨Q,hQ,hf'⟩ := X.designation_order h hi P i T true
  let Y : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (X.outerGate D i T) b s ∧ act f p c) f
  refine ⟨Q,Y,?_,?_⟩
  · have hh : Tuza.Requests.bill Y + X.designationFee i T true ≤ 18 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,Tuza.Requests.activation B.triangle]
      simpa only [div_eq_mul_inv,one_mul] using X.outer_cost D i T
    have ha := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at ha
    linarith only [ha,hQ]
  intro K b σ c s hu hd
  refine ⟨⟨hf' b (.inl rfl),?_⟩,B.open_triad⟩
  by_contra hn
  have hm := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible (X.entry_single i) hf) B.trial.blue
  exact disjoint_left.mp hd (by simp : f ∈ _) (mem_buy ⟨hn,hm⟩)

omit hi in
theorem short_reserve (A : C.ThirdGrowth (X.entry i) e f g r)
    (hb : (C.baseTriangles f).card ≤ 1) (hn : ¬ ∃ b d t,
      C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 11/2 ∧
      ∀ b σ c T, T ∈ C.baseTriangles f → ¬K.secured b σ c T → ¬Disjoint T (Y b σ c) := by
  by_cases he : C.baseTriangles f = ∅
  · exact ⟨fun _ _ _ => ∅,by norm_num [markBill],by simp [he]⟩
  obtain ⟨T,ht⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨hh,q,d,t,H,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  have hm : t ∈ C.marks := hr.resolve_left fun ho =>
    hn ⟨q,d,t,⟨A.second,A.fg.symm,hh,H,hr⟩,ho⟩
  refine ⟨fun b σ c => if b then ∅ else K.payMark f q t (fun _ => True) σ c,?_,?_⟩
  · simpa [markBill] using K.grouped_mark h.feasible hh hm
  intro b σ c T hT hu hd
  obtain rfl := card_le_one.mp hb T hT _ ht
  have ha := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single A.second) (H.blue h.feasible)
  have ho : t ∉ K.buy b σ c := fun h' => hu ⟨t,by simp,.inr h'⟩
  cases b
  · exact disjoint_left.mp hd (by simp : f ∈ _)
      ((K.mark_hits (s := t) (P := fun _ => True) trivial ha).resolve_left ho)
  exact ho (K.paid_head h.feasible σ hm (Tuza.Requests.red_same hh c ha))

end
end Tuza.ColorPlan.RegularIndex
