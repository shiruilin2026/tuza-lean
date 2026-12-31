import Tuza.ClaimExposure

/-! # Fallback cost with no permissions from the other endpoint -/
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


theorem no_consent {p : ℚ} {z : ℝ}
    (A : C.WithConsent (X.entry i) (fun _ => noneAllowed (ContactIndex V)) p) (hp : p ≤ z) :
    X.MarkClaim K P D L i z := by
  obtain ⟨B,hq,hB⟩ := A
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => X.noRequests,
    fun _ s b _ c => B b s c,?_,?_,fun j => False.elim (notMem_empty _ j.property)⟩
  · rw [Fintype.expect_const,mark_splits,TicketSite.nil_fee,X.no_orders]
    simpa using ((Rat.cast_le (K := ℝ)).mpr hq).trans hp
  intro w b σ c s T e k I _ hn hd
  exact False.elim (hB K b σ c s T e k I hn hd).2

theorem pair_and_long {z : ℝ} (he : e ∈ G.edgeSet) (A : C.PayTogether T U r)
    (hh : ∀ ⦃W g k⦄, C.Incidence (X.entry i) W g k → g = e ∨ W = T ∨ W = U)
    (hz : 203/2 ≤ z) : X.MarkClaim K P D L i z := by
  obtain ⟨M,N,H⟩ := A
  let B := Tuza.Requests.long (ContactIndex V) e
  let F' := noneAllowed (ContactIndex V)
  let R := cancelPair F' F' M N r
  apply X.no_consent K P D L (p := 203/2) _ (by simpa using hz)
  refine ⟨fun b s c => B b s c ∪ R b s c,?_,?_⟩
  · have hl : Tuza.Requests.bill B = 58 := long_edge_bill _ he
    have hr : Tuza.Requests.bill R ≤ 87/2 := H.rates.full _ r
    linarith only [bill_union B R,hl,hr]
  intro K b σ c s W g k J hn hd
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp hd
  have hp := H.protects F' F' K b σ c s
  exfalso
  rcases hh J with hge|rfl|rfl
  · subst g
    have hm : e ∈ W := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := J; simp
    exact disjoint_left.mp hl hm (mem_buy (J.unpaid hn).1)
  · exact hp.1 hn hr
  exact hp.2 hn hr


include h in
theorem universal_P (A : C.PatternP (X.entry i) T W) : X.MarkClaim K P D L i 107 := by
  obtain ⟨e,r,he,H,hH⟩ := A.rules
  exact X.pair_and_long K P D L he H hH (by norm_num)

theorem patterns_direct (A : C.OuterDesignations (X.entry i)) : X.MarkClaim K P D L i (203/2) := by
  rcases A with ⟨T,U,H,_⟩|⟨T,H,_⟩|⟨T,U,W,Z,e,r,H,_⟩
  · obtain ⟨e,r,he,R,hR⟩ := H.rules
    exact X.pair_and_long K P D L he R hR le_rfl
  · exact X.no_consent K P D L (H.pay (fun _ => noneAllowed _) (u := -11/2)
      (by rw [units_none]; norm_num)) (by norm_num)
  refine X.pair_and_long K P D L H.edge H.short ?_ le_rfl
  intro R g k I
  rcases H.paid I with ht|hu|he
  · exact .inr (.inl ht)
  · exact .inr (.inr hu)
  exact .inl he

end
end Tuza.ColorPlan.RegularIndex

