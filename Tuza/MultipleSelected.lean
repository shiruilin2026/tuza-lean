import Tuza.MultipleLinkedBill

/-! # A bound incorporating overlap of actual denials (§16) -/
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


namespace MultipleLengths
variable (A : C.MultipleLengths u v x) (hg : C.fullTriangles s(u,v) = ∅)
include A hg

omit hg
include h hinj
theorem independent_heads (hx : (C.exteriorBases s(v,x)).card < 2) :
    ∃ Z : (V → Bool) → Edges V,
      (∀ c, C.outerCovered s(u,x) c (Z c) ∧ C.outerCovered s(v,x) c (Z c)) ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 63 := by
  refine ⟨fun c => C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c,
    fun c => ⟨C.outer_hit _ _ subset_union_left,C.outer_hit _ _ subset_union_right⟩,?_⟩
  have hh := expect_le_expect (s := univ) fun c _ =>
    (show ((C.takeOuter s(u,x) c ∪ C.takeOuter s(v,x) c).card : ℚ) ≤
        (C.takeOuter s(u,x) c).card + (C.takeOuter s(v,x) c).card by exact_mod_cast card_union_le _ _)
  rw [expect_add_distrib] at hh
  simp only [outer_card] at hh
  obtain ⟨hf,he,_⟩ := A.arms h
  have hu := h.feasible.occupied_edges (IsFeasible.single_sub A.single he)
  have hv := h.feasible.occupied_edges (IsFeasible.single_sub A.single hf)
  by_cases hb : 3 ≤ (C.baseTriangles s(u,x)).card
  · have hc := card_le_card (show C.exteriorBases s(v,x) ⊆ C.baseTriangles s(v,x)
        from filter_subset ..)
    rw [A.no_base h hinj hb,card_empty] at hc
    have ht := outerTests_rate (C := C) h.feasible hv (n := 2) (by rw [A.two]; omega)
    have hs : mass (longTake s(u,x) (C.outerTests s(u,x))) ≤ 1/2 :=
      (longTake_bound h.feasible hu (C.outerTests_spec _)).trans
        (sub_le_self _ (Credits.halfPow_nonneg _))
    norm_num [halfPow,mass] at ht hs
    linarith only [hh,ht,hs]
  have ht := outerTests_rate (C := C) h.feasible hv (n := 3) (by rw [A.two]; omega)
  have hs := outerTests_rate (C := C) h.feasible hu (n := 3)
    (by rw [A.short]; have := (A.counts h hinj).2; omega)
  norm_num [halfPow,mass] at ht hs
  linarith only [hh,ht,hs]

include hg in
theorem independent_direct (K : C.BlockKit) (hx : (C.exteriorBases s(v,x)).card < 2) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 417/4 ∧
      ∀ b σ c T e k, C.Incidence (tri u v x) T e k → ¬ C.Dispensable (tri u v x) T →
        ¬ K.secured b σ c T → ¬Disjoint T (Y b σ c) := by
  obtain ⟨Z,hz,hq⟩ := A.independent_heads h hinj hx
  obtain ⟨Y,hY,hp⟩ := A.home h hinj hg K
  refine ⟨fun b σ c => if b then Z c else Y c σ,?_,?_⟩
  · simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
    linarith only [hq,hp,tail_cap C s(v,x) s(u,x)]
  rintro (_|_) σ c T e k I hd hu
  · exact hY c σ T e k I hd hu
  have hc : C.outerCovered e c (Z c) := (where_paid hg I).elim
    (fun he => he.symm ▸ (hz c).1) (fun he => he.symm ▸ (hz c).2)
  obtain ⟨ht,_,_,he,p,hp,r,hr,_,rfl⟩ := I
  have ha := BlockKit.unpaid_act hu he hp
  have ho := hr.resolve_right fun hm => hu ⟨_,by simp,.inr
    (K.paid_head h.feasible σ hm (Tuza.Requests.red_same ht c ha))⟩
  exact hc p hp r ho ht ha

end MultipleLengths

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

include h hinj in
theorem multiple_independent (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (hx : (C.exteriorBases s(v,x)).card < 2) : X.MarkClaim K P D L i (417/4) := by
  obtain ⟨Y,hq,hY⟩ := A.independent_direct h hinj hg K hx
  rw [←he] at hY
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => X.noRequests,fun _ _ => Y,?_,?_,
    fun j => False.elim (notMem_empty _ j.property)⟩
  · simp only [X.no_orders P,zero_add,Fintype.expect_const,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    simpa using (Rat.cast_le (K := ℝ)).mpr hq
  exact fun _ b σ c _ T e k I hd hu ha => (hY b σ c T e k I hd hu ha).elim

include h hinj in
theorem multiple_selected (Z : C.KLabels X.shortMembers)
    (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) :
    X.MarkClaim K P X.paidSitesAll (X.selectedRule Z) i (417/4) := by
  by_cases hx : 2 ≤ (C.exteriorBases s(v,x)).card
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.claim_mark K P _ _
      (X.linked_payment h hinj K P Z he A hg hx)
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  exact X.multiple_independent h hinj K P _ _ he A hg (lt_of_not_ge hx)

end RegularIndex
end
end Tuza.ColorPlan
