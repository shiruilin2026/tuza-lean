import Tuza.TailCollect

/-! # Short requests paid jointly with the dispensable-edge purchases -/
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



include h
theorem outer_tail_budget {p : ℝ} (A : X.OuterBill P D L i p) :
    X.TailClaim K P D L i p := by
  obtain ⟨Q,B,hq,hB⟩ := A
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => Q,fun w s b _ c => B w b s c,?_,?_,?_⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr (TicketSite.nil C (X.entry_single i)).net_le)).trans ?_
    simp only [ClaimCost,TicketSite.nil_fee,Rat.cast_zero,add_zero,mark_splits,expect_add_distrib,
      Fintype.expect_const]
    simpa [Fintype.expect_eq_sum_div_card] using hq
  · intro w b σ c s T e k I hd hn hh
    obtain ⟨hp,hg⟩ := hB w K b σ c s T e k I hn hh
    rcases X.outer_obligation h D L I hp hg with ⟨rfl,j,J⟩|H
    · obtain ⟨_,_,hj,f,k,I',_⟩ := J
      exact .inl ⟨rfl,j,mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_filter.mp hh).2 _ hj⟩,f,k,I',hj⟩
    exact .inr (.inr (.inr H))
  exact fun j => False.elim (notMem_empty _ j.property)


include hi
theorem prime_tail_budget {z : ℝ} (A : C.PrimeRule (X.entry i) T W e f r)
    (hp : ((116 * rate (C.fullTriangles e).card + lightPrice (X.outerType D i T) : ℚ) : ℝ) ≤ z) :
    X.TailClaim K P D L i z := by
  obtain ⟨Z,_,hz,hc⟩ := prime_purchase (C := C) h.feasible A.single A.long (Subset.refl _)
  obtain ⟨R,_,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf : R.fee = 27/4 := by simpa using hfee
  obtain ⟨M,N,H⟩ := A.payment
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i T true
  let Y := cancelPair (X.outerGate D i T) lightGate M N r
  let Z' : SplitPurchase V := fun _ _ c => Z c
  refine ⟨R,fun _ => Q,fun _ s b _ c => Z' b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans ?_
    simp only [ClaimCost,Fintype.expect_const,mark_splits,hf]
    have hZ : Tuza.Requests.bill Z' ≤ 116 * rate (C.fullTriangles e).card := by
      simp only [Tuza.Requests.bill,Tuza.Requests.price,Z',Fintype.expect_const]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    have hy : Tuza.Requests.bill Y + X.designationFee i T true + 27/4 ≤
        lightPrice (X.outerType D i T) := X.prime_price D i T H.rates r
    have ht : Tuza.Requests.bill (fun b s c => Z' b s c ∪ Y b s c) +
        X.designationFee i T true + 27/4 ≤ 116 * rate (C.fullTriangles e).card + lightPrice (X.outerType D i T) := by
      linarith only [bill_union Z' Y,hZ,hy]
    have hh := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at hh hp ⊢
    linarith only [hQ,hh,hp]
  intro w b σ c s U g k I hd hu hh
  have hpay := H.protects (X.outerGate D i T) lightGate K b σ c s
  have hy := hh.mono_right subset_union_right
  rcases A.complete I with rfl|rfl|rfl
  · exact False.elim (hc K b σ c U I.full hu (hh.mono_right subset_union_left))
  · rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I A.partner
        (.inl ⟨⟨hF b (.inl rfl),hpay.1 hu hy⟩,open_basic A.primary⟩) with ⟨rfl,j,J⟩|H'
    · obtain ⟨_,_,hj,f,k,I',_⟩ := J
      exact .inl ⟨rfl,j,mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_filter.mp hh).2 _ hj⟩,f,k,I',hj⟩
    exact .inr (.inr (.inr H'))
  have hb : b = true := hpay.2 hu hy
  subst b
  exact .inr (.inr (.inl (hDue K σ c _ (mem_singleton_self _) hu)))


theorem prime_tail_cap (A : C.PrimeRule (X.entry i) T W e f r) :
    X.TailClaim K P D L i (375/4) := by
  apply X.prime_tail_budget h hi K P D L A
  have ht : (116:ℚ) * rate (C.fullTriangles e).card + lightPrice (X.outerType D i T) ≤ 375/4 := by
    linarith only [duo_rate_cap (C.fullTriangles e).card,light_le (X.outerType D i T)]
  simpa using (Rat.cast_le (K := ℝ)).mpr ht

end
end Tuza.ColorPlan.RegularIndex
