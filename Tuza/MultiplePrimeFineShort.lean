import Tuza.MultiplePrimeFinePaid

/-! # Additional purchases at the short arm of a prime rule -/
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
theorem prime_free_fine (A : C.PrimeRule (X.entry i) T W e f r)
    (hs : ¬X.promised i T) (ht : ¬X.ToRegular i T) (hfree : C.FreeHead T)
    (htail : X.outerType D i T = .tails) :
    X.PrimePaid K P D L i (151/2) := by
  obtain ⟨Z,_,hz,hc⟩ := prime_purchase (C := C) h.feasible A.single A.long (Subset.refl _)
  obtain ⟨R,hr,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf : R.fee = 27/4 := by simpa using hfee
  obtain ⟨M,N,H⟩ := A.payment
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i T true
  let Y : SplitPurchase V := Tuza.Requests.buy (fun b s c => denied lightGate b s ∧ N c) r
  let Z' : SplitPurchase V := fun _ _ c => Z c
  refine ⟨R,fun _ => Q,fun _ s b _ c => Z' b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · have hfee' := R.light_net hR hr hf
    simp only [ClaimCost,Fintype.expect_const,mark_splits,hfee']
    have hZ : Tuza.Requests.bill Z' ≤ 116 * rate (C.fullTriangles e).card := by
      simp only [Tuza.Requests.bill,Tuza.Requests.price,Z',Fintype.expect_const]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    have hy : Tuza.Requests.bill Y = 11 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,units_light,H.rates.second]
      norm_num
    simp [designationFee,ht] at hQ
    have htot : Tuza.Requests.bill (fun b s c => Z' b s c ∪ Y b s c) ≤ 69 := by
      linarith only [bill_union Z' Y,hZ,hy,duo_rate_cap (C.fullTriangles e).card]
    have hh := (Rat.cast_le (K := ℝ)).mpr htot
    push_cast at hh ⊢
    linarith only [hQ,hh]
  intro w b σ c s U g k I hd hu hh
  have hy := hh.mono_right subset_union_right
  rcases A.complete I with rfl|rfl|rfl
  · exact False.elim (hc K b σ c U I.full hu (hh.mono_right subset_union_left))
  · cases b
    · have hg : X.promiseGate D false i U false s := by
        simp [promiseGate,hs,outerGate,htail,issued,allow]
      rcases X.promise_use h D L false (w := w) I A.partner (open_basic A.primary)
          (hF false (.inl rfl)) hg with hx|hx|hx
      · exact (Bool.false_ne_true hx.1).elim
      · exact .inr (.inl hx)
      exact .inr (.inr (.inr hx))
    exact .inl ⟨rfl,.inr hfree⟩
  cases b
  · exact (disjoint_left.mp hy H.right
      (mem_buy ⟨Bool.false_ne_true,(H.need K false σ c).2 hu⟩)).elim
  exact .inr (.inr (.inl (hDue K σ c _ (mem_singleton_self _) hu)))

variable (v : Bool)

theorem prime_regular_fine (A : C.PrimeRule (X.entry i) T W e f r)
    (hs : ¬X.promised i T) (ht : X.ToRegular i T) :
    X.HeadPaid K P D L v i (361/4) := by
  obtain ⟨Z,_,hz,hc⟩ := prime_purchase (C := C) h.feasible A.single A.long (Subset.refl _)
  obtain ⟨R,hr,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf : R.fee = 27/4 := by simpa using hfee
  obtain ⟨M,N,H⟩ := A.payment
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i T true
  let Y := cancelPair (X.promiseGate D v i T) lightGate M N r
  let Z' : SplitPurchase V := fun _ _ c => Z c
  refine ⟨R,fun _ => Q,fun _ s b _ c => Z' b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · have hfee' := R.light_net hR hr hf
    simp only [ClaimCost,Fintype.expect_const,mark_splits,hfee']
    have hZ : Tuza.Requests.bill Z' ≤ 116 * rate (C.fullTriangles e).card := by
      simp only [Tuza.Requests.bill,Tuza.Requests.price,Z',Fintype.expect_const]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    have hy : Tuza.Requests.bill Y + X.designationFee i T true + 27/4 ≤
        28 := by
      unfold Y
      rw [promiseGate,ite_eq_right hs]
      refine (X.prime_price D i T H.rates r).trans ?_
      rw [outerType,ite_eq_left ht]
      decide +kernel
    have ht : Tuza.Requests.bill (fun b s c => Z' b s c ∪ Y b s c) +
        X.designationFee i T true + 27/4 ≤ 86 := by
      linarith only [bill_union Z' Y,hZ,hy,duo_rate_cap (C.fullTriangles e).card]
    have hh := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at hh ⊢
    linarith only [hQ,hh]
  intro w b σ c s U g k I hd hu hh
  have hpay := H.protects (X.promiseGate D v i T) lightGate K b σ c s
  have hy := hh.mono_right subset_union_right
  rcases A.complete I with rfl|rfl|rfl
  · exact False.elim (hc K b σ c U I.full hu (hh.mono_right subset_union_left))
  · exact (X.promise_use h D L v (w := w) I A.partner (open_basic A.primary) (hF b (.inl rfl))
      (hpay.1 hu hy)).imp_right (fun ht => ht.imp_right Or.inr)
  have hb : b = true := hpay.2 hu hy
  subst b
  exact .inr (.inr (.inl (hDue K σ c _ (mem_singleton_self _) hu)))

end
end Tuza.ColorPlan.RegularIndex
