import Tuza.MultipleReserveCases

/-! # The net fee at the remaining single light contact -/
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

theorem reserve_prime_net (A : C.PrimeRule (X.entry i) T W e f r) :
    X.NetClaim K P D L (fun _ _ _ _ _ _ => False) i 99 := by
  obtain ⟨R,hR',hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf := R.light_net hR hR' (by simpa using hfee)
  obtain ⟨M,N,H⟩ := A.payment
  let Z := Tuza.Requests.long (ContactIndex V) e
  let E := noneAllowed (ContactIndex V)
  let Y := cancelPair E lightGate M N r
  refine ⟨R,fun _ => X.noRequests,fun _ s b _ c => Z b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · unfold ClaimCost
    rw [Fintype.expect_const,mark_splits,hf,X.no_orders]
    have hz : Tuza.Requests.bill Z = 58 :=
      long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.long))
    have hy : Tuza.Requests.bill Y ≤ 69/2 := by
      refine (H.rates.relief E lightGate r).trans ?_
      rw [show units E = 0 from units_none,units_light]
      norm_num
    have hh := (Rat.cast_le (K := ℝ)).mpr ((bill_union Z Y).trans (add_le_add hz.le hy))
    push_cast at hh ⊢
    linarith only [hh]
  intro w
  refine ⟨fun _ _ _ _ _ h => False.elim h,?_⟩
  intro b σ c s U g k I _ hu hh
  have hp := H.protects E lightGate K b σ c s
  have hy := hh.mono_right subset_union_right
  rcases A.complete I with hg|rfl|rfl
  · subst g
    have ha : e ∈ U := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    exact False.elim (disjoint_left.mp hh ha (mem_union_left _ (mem_buy (I.unpaid hu).1)))
  · exact False.elim (hp.1 hu hy)
  have hb : b = true := hp.2 hu hy
  subst b
  exact .inr (.inr (.inl (hDue K σ c _ (mem_singleton_self _) hu)))


variable {E : Edges V}
include hi
theorem reserve_prime_assist (A : C.PrimeRule (X.entry i) T W e f r) :
    X.Assisted K P D L E i (187/2) := by
  obtain ⟨Z,_,hz,hc⟩ := prime_purchase (C := C) h.feasible A.single A.long (Subset.refl _)
  obtain ⟨R,hR',hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf := R.light_net hR hR' (by simpa using hfee)
  obtain ⟨M,N,H⟩ := A.payment
  obtain ⟨Q,hQ,hF⟩ := X.designation_order h hi P i T true
  let Y := cancelPair (X.outerGate D i T) lightGate M N r
  let Z' : SplitPurchase V := fun _ _ c => Z c
  refine ⟨R,fun _ => Q,fun _ s b _ c => Z' b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · simp only [ClaimCost,Fintype.expect_const,mark_splits,hf]
    have hZ : Tuza.Requests.bill Z' ≤ 116 * rate (C.fullTriangles e).card := by
      simp only [Tuza.Requests.bill,Tuza.Requests.price,Z',Fintype.expect_const]
      exact mul_le_mul_of_nonneg_left hz (by norm_num)
    have hy : Tuza.Requests.bill Y + X.designationFee i T true + 27/4 ≤
        lightPrice (X.outerType D i T) := X.prime_price D i T H.rates r
    have ht : Tuza.Requests.bill (fun b s c => Z' b s c ∪ Y b s c) +
        X.designationFee i T true + 27/4 ≤ 116 * rate (C.fullTriangles e).card + lightPrice (X.outerType D i T) := by
      linarith only [bill_union Z' Y,hZ,hy]
    have hh := (Rat.cast_le (K := ℝ)).mpr ht
    have hp : (116:ℚ) * rate (C.fullTriangles e).card + lightPrice (X.outerType D i T) ≤ 375/4 := by
      linarith only [duo_rate_cap (C.fullTriangles e).card,light_le (X.outerType D i T)]
    have hp' := (Rat.cast_le (K := ℝ)).mpr hp
    push_cast at hh hp' ⊢
    linarith only [hQ,hh,hp']
  intro w b σ c s U g k I hd hu hh
  have hpay := H.protects (X.outerGate D i T) lightGate K b σ c s
  have hy := hh.mono_right subset_union_right
  rcases A.complete I with rfl|rfl|rfl
  · exact False.elim (hc K b σ c U I.full hu (hh.mono_right subset_union_left))
  · rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I A.partner
        (.inl ⟨⟨hF b (.inl rfl),hpay.1 hu hy⟩,open_basic A.primary⟩) with ⟨rfl,j,J⟩|H'
    · exact (X.assist_opposite (E := E) rfl J).imp_right Or.inl
    exact .inr (.inr (.inr H'))
  have hb : b = true := hpay.2 hu hy
  subst b
  exact .inr (.inr (.inl (hDue K σ c _ (mem_singleton_self _) hu)))



theorem reserve_prime (A : C.PrimeRule (X.entry i) T W e f r) :
    X.ReservePrices i 99 (187/2) 76 :=
  fun K P _ _ => ⟨X.reserve_prime_net h K P _ _ A,X.reserve_prime_assist h hi K P _ _ A,
    X.prime_covered h hi K P _ _ A⟩

end
end Tuza.ColorPlan.RegularIndex
