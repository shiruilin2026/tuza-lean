import Tuza.MultiplePooledLow

/-! # The selected-rule allowance is at most 203/2 for all multiple-addition sites -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hinj hg

theorem no_long_outer (hx : (C.exteriorBases s(v,x)).card = 0)
    (hy : (C.exteriorBases s(u,x)).card ≤ 2) :
    X.MarkPageBill K P D L i (399/4) := by
  have hv : C.basicTriangles s(u,x) ∪ C.exteriorBases s(u,x) ⊆ C.fullTriangles s(u,x) :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full h.feasible C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z,_,hc,hZ⟩ := duo_purchase h.feasible A.single (A.arms h).2.1 hv
  have hcost : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 63/2 := by
    have hh := card_union_le (C.basicTriangles s(u,x)) (C.exteriorBases s(u,x))
    rw [A.short] at hh
    refine hc.trans ((mul_le_mul_of_nonneg_left (duo_rate (b := 3) (by omega)) (by norm_num)).trans ?_)
    decide +kernel
  obtain ⟨Y,hY,hp⟩ := A.home h hinj hg K
  obtain ⟨T,R,B,B',hl,H⟩ := list_payment h A.single (A.arms h).1 A.two
  have hb := X.neither_allowed K P D L (i := i) H
  rw [←hl] at hb
  refine X.finish_bill K P D L (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) (fun b σ c => if b then Z c else Y c σ) hb ?_ ?_
  · rintro (_|_) σ c T e k I hn hu hdis
    · rw [he] at I hn
      exact (hY c σ T e k I hn hu hdis).elim
    have hj := (I.at_outer h.feasible hu).1
    rw [he] at I
    rcases where_paid hg I with rfl|rfl
    · exact (hZ K σ c T (mem_union.mpr (hj.imp I.basic I.option)) hu hdis).elim
    exact .inr ⟨rfl,I.basic (hj.resolve_right fun H => notMem_empty _
      ((card_eq_zero.mp hx) ▸ I.option H))⟩
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,TicketSite.nil_fee]
  have hh : 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((Y c σ).card : ℚ)) +
      0 + 27 ≤ 399/4 := by linarith only [hp,hcost,tail_cap C s(v,x) s(u,x)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh

theorem single_exterior (hx : (C.exteriorBases s(v,x)).card ≤ 1) :
    X.MarkPageBill K P D L i (203/2) := by
  by_cases hy : 3 ≤ (C.exteriorBases s(u,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.pooled_high h hinj K P D L he A hg hy
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  by_cases hn : (C.exteriorBases s(v,x)).card = 0
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.no_long_outer h hinj K P D L he A hg hn (by omega)
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hc : 3 ≤ (C.baseTriangles s(u,x)).card := by have := A.bases; omega
    have hw := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hc,card_empty] at hw
    omega
  have hm := X.pooled_low h hinj K P D L he A hg (by omega) hb
    (P' := 203/2) (by rw [show (C.exteriorBases s(v,x)).card = 1 by omega]; decide +kernel)
  simpa using hm

theorem multiple_repriced (Z : C.KLabels X.shortMembers) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (203/2) := by
  apply X.claim_mark
  by_cases hx : 2 ≤ (C.exteriorBases s(v,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.linked_payment h hinj K P Z he A hg hx
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  exact X.single_exterior h hinj K P _ _ he A hg (by omega)

theorem multiple_any :
    X.MarkClaim K P D L i (415/4) := by
  apply X.claim_mark
  by_cases hx : 2 ≤ (C.exteriorBases s(v,x)).card
  case neg =>
    obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.single_exterior h hinj K P D L he A hg (by omega)
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  have hb : (C.baseTriangles s(u,x)).card = 2 := by
    by_contra hh
    have hc : 3 ≤ (C.baseTriangles s(u,x)).card := by have := A.bases; omega
    have hw := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hc,card_empty] at hw
    omega
  obtain ⟨h1,h2⟩ := A.counts h hinj
  have hm := X.pooled_low h hinj K P D L he A hg (by omega) hb
    (P' := 415/4) (by rw [show (C.exteriorBases s(v,x)).card = 2 by omega]; decide +kernel)
  simpa using hm

end RegularIndex
end
end Tuza.ColorPlan
