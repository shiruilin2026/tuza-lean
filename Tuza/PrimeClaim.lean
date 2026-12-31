import Tuza.PrimeGate

/-! # A marked purchase for the short contact with an extra base -/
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

theorem prime_budget {z : ℝ} (A : C.PrimeRule (X.entry i) T W e f r)
    (hr : X.ScarceOpposite i)
    (hp : ((116 * rate (C.fullTriangles e).card + lightPrice (X.outerType D i T) : ℚ) : ℝ) ≤ z) :
    X.MarkClaim K P D L i z := by
  obtain ⟨Z,_,hz,hc⟩ := prime_purchase (C := C) h.feasible A.single A.long (Subset.refl _)
  obtain ⟨R,_,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf : R.fee = 27/4 := by simpa using hfee
  obtain ⟨M,N,H⟩ := A.payment
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i T true
  let Y := cancelPair (X.outerGate D i T) lightGate M N r
  let Z' : SplitPurchase V := fun _ _ c => Z c
  refine ⟨R,fun _ => Q,fun _ s b _ c => Z' b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · rw [Fintype.expect_const,mark_splits,hf]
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
    · exact .inl ⟨rfl,⟨_,hr I hd J⟩,J.2.2.2⟩
    exact .inr (.inr H')
  have hb : b = true := hpay.2 hu hy
  subst b
  exact .inr (.inl (hDue K σ c _ (mem_singleton_self _) hu))

theorem prime_claim (A : C.PrimeRule (X.entry i) T W e f r)
    (hr : X.ScarceOpposite i)
    (hp : 116 * rate (C.fullTriangles e).card + lightPrice (X.outerType D i T) ≤ 86) :
    X.MarkClaim K P D L i 86 := by
  apply X.prime_budget h hi K P D L A hr
  simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hp

end
end Tuza.ColorPlan.RegularIndex
