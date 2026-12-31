import Tuza.PairBlockBill

/-! # Combining the long edge with a single tails payment -/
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






theorem pair_reverse (A : C.PatternP (X.entry i) T U) : C.PatternP (X.entry i) U T := by
  obtain ⟨e,r,he,H,hA⟩ := A.rules
  exact ⟨A.second,A.first,e,r,he,H.flip,fun _ _ _ I => (hA I).imp_right Or.symm⟩

include h in
theorem pair_block_purchase (A : C.PatternP (X.entry i) T U) (J : OpenTriad G F U)
    (hp : X.promised i T) (hs : ¬X.promised i U) (hm : X.outerType D i U ≠ .mutual)
    (H : X.PairBlockBill K P D L i U) : X.PrimePaid K P D L i 78 := by
  obtain ⟨Q,B,hB,hF,hU⟩ := H
  obtain ⟨e,r,he,⟨M,N,H⟩,hA⟩ := A.rules
  let Z := Tuza.Requests.long (ContactIndex V) e
  let Y : SplitPurchase V := Tuza.Requests.buy (fun b s c => denied lightGate b s ∧ M c) r
  let W : SplitPurchase V := fun b s c => Z b s c ∪ Y b s c
  let V' (w : JointDraw V) : SplitPurchase V := fun b s c => W b s c ∪ B w b s c
  let R := TicketSite.nil C (X.entry_single i)
  refine ⟨R,fun _ => Q,fun w s b _ c => V' w b s c,?_,?_,
    fun a => False.elim (notMem_empty _ a.property)⟩
  · have hz : Tuza.Requests.bill Z = 58 := long_edge_bill _ he
    have hy : Tuza.Requests.bill Y = 11 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,units_light,H.rates.first]
      norm_num
    have hw : Tuza.Requests.bill W ≤ 69 := by
      unfold W
      linarith only [hz,hy,bill_union Z Y]
    have hv : (𝔼 w, Tuza.Requests.bill (V' w)) ≤ 69 + (𝔼 w, Tuza.Requests.bill (B w)) := by
      have hh := expect_le_expect (s := univ) fun w _ => bill_union W (B w)
      rw [expect_add_distrib,Fintype.expect_const] at hh
      exact hh.trans (add_le_add_left hw _)
    have hq : X.totalOrders P Q + (↑(𝔼 w, Tuza.Requests.bill (V' w)) : ℝ) ≤ 78 := by
      have hh := (Rat.cast_le (K := ℝ)).mpr hv
      rw [Rat.cast_add,Rat.cast_ofNat] at hh
      linarith only [hh,hB]
    refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans ?_
    simp only [R,ClaimCost,TicketSite.nil_fee,Rat.cast_zero,add_zero,mark_splits,
      expect_add_distrib,Fintype.expect_const]
    simpa [Fintype.expect_eq_sum_div_card] using hq
  intro w b σ c s S g k I hd hn ha
  obtain ⟨hw,hb⟩ := disjoint_union_right.mp ha
  obtain ⟨hz,hy⟩ := disjoint_union_right.mp hw
  rcases hA I with hge|rfl|rfl
  · subst g
    exact False.elim (disjoint_left.mp hz I.demand_mem (mem_buy (I.unpaid hn).1))
  · cases b
    · exact (disjoint_left.mp hy H.left
        (mem_buy ⟨Bool.false_ne_true,(H.need K false σ c).1 hn⟩)).elim
    exact .inl ⟨rfl,.inl hp.2⟩
  cases b
  · have hg : X.promiseGate D false i S false s := by
      rw [promiseGate,ite_eq_right hs,outerGate]
      cases H : X.outerType D i S <;> simp [issued,allow]
      exact (hm H).elim
    rcases X.promise_use h D L false (w := w) I A.second J hF hg with hx|hx|hx
    · exact (Bool.false_ne_true hx.1).elim
    · exact .inr (.inl hx)
    exact .inr (.inr (.inr hx))
  exact (hU w σ c s g k I hd hn hb).elim
    (fun hh => .inl ⟨rfl,.inr hh⟩) (fun hh => .inr (.inr (.inr hh)))

end
end Tuza.ColorPlan.RegularIndex
