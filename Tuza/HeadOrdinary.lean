import Tuza.HeadPromises

/-! # The two ordinary designations using the same edge -/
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




variable (v : Bool)

def pairTarget (i : Fin (singleCount F)) (T U : Edges V) : ℚ :=
  if X.promised i T ∧ X.promised i U then (if v then 149/2 else 203/2)
  else if X.promised i T ∨ X.promised i U then (if v then 87 else 96)
  else 86

theorem head_target {M N : Event V} (H : C.PaymentPair T U r M N) :
    Tuza.Requests.bill (cancelPair (X.promiseGate D v i T) (X.promiseGate D v i U) M N r) +
      (X.designationFee i T true + X.designationFee i U true) ≤ X.pairTarget v i T U - 58 := by
  by_cases hb : X.promised i T ∧ X.promised i U
  · rw [pairTarget,ite_eq_left hb]
    have h' := H.rates.price (X.promiseGate D v i T) (X.promiseGate D v i U) r
    cases v <;> simp only [promiseGate,hb.1,hb.2,↓reduceIte,Bool.false_eq_true,and_self,
      designationFee,hb.1.1,hb.2.1,units_none,units_light] at h' ⊢
    · linarith only [h', units_nonneg (fun b s => noneAllowed (ContactIndex V) b s ∧ noneAllowed _ b s)]
    · linarith only [h']
  rw [pairTarget,ite_eq_right hb]
  split
  · rename_i he
    have h₁ := X.promise_gain D v i T
    have h₂ := X.promise_gain D v i U
    have hu := H.rates.relief (X.promiseGate D v i T) (X.promiseGate D v i U) r
    rcases he with hp|hp
    · have hn : ¬ X.promised i U := fun h => hb ⟨hp,h⟩
      cases v <;> simp only [hp,hn,Bool.false_eq_true,↓reduceIte] at h₁ h₂ ⊢ <;>
        linarith only [hu,h₁,h₂]
    have hn : ¬ X.promised i T := fun h => hb ⟨h,hp⟩
    cases v <;> simp only [hp,hn,Bool.false_eq_true,↓reduceIte] at h₁ h₂ ⊢ <;>
      linarith only [hu,h₁,h₂]
  rename_i hn
  have hh := H.rates.ordinary (X.outerType D i T) (X.outerType D i U)
    (X.splitSide i T) (X.splitSide i U) H.distinct r
  rw [X.outer_fee,X.outer_fee] at hh
  simp only [promiseGate,(not_or.mp hn).1,(not_or.mp hn).2,↓reduceIte,outerGate]
  linarith only [hh]


include h hi in
theorem head_ordinary (A : C.PatternP (X.entry i) T U)
    (E : OpenTriad G F T) (J : OpenTriad G F U) :
    X.HeadPaid K P D L v i (X.pairTarget v i T U) := by
  obtain ⟨e,r,he,⟨M,N,H⟩,hp⟩ := A.rules
  obtain ⟨Q,hQ,hT,hU⟩ := X.route_pair h hi P i T U true true
  let Z := Tuza.Requests.long (ContactIndex V) e
  let Y := cancelPair (X.promiseGate D v i T) (X.promiseGate D v i U) M N r
  let R := TicketSite.nil C (X.entry_single i)
  refine ⟨R,fun _ => Q,fun _ s b _ c => Z b s c ∪ Y b s c,?_,?_,
    fun a => False.elim (notMem_empty _ a.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans ?_
    simp only [R,ClaimCost,Fintype.expect_const,mark_splits,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    have hz : Tuza.Requests.bill Z = 58 := long_edge_bill _ he
    have hu : Tuza.Requests.bill (fun b s c => Z b s c ∪ Y b s c) +
        (X.designationFee i T true + X.designationFee i U true) ≤ X.pairTarget v i T U := by
      linarith only [X.head_target D v (i := i) H,hz,bill_union Z Y]
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hu' hQ
    linarith only [hu',hQ]
  intro w b σ c s W g k I _ hn ha
  have hY := H.protects (X.promiseGate D v i T) (X.promiseGate D v i U) K b σ c s
  have hy := ha.mono_right subset_union_right
  rcases hp I with hge|rfl|rfl
  · subst g
    exact False.elim (disjoint_left.mp ha I.demand_mem (mem_union_left _ (mem_buy (I.unpaid hn).1)))
  · exact (X.promise_use h D L v (w := w) I A.first E (hT b (.inl rfl))
      (hY.1 hn hy)).imp_right (fun ht => ht.imp_right Or.inr)
  exact (X.promise_use h D L v (w := w) I A.second J (hU b (.inl rfl))
    (hY.2 hn hy)).imp_right (fun ht => ht.imp_right Or.inr)

end
end Tuza.ColorPlan.RegularIndex
