import Tuza.Unified21Boundary
import Tuza.TripleLight

/-! # The five-contact light payment is already local

Keep the witnesses of locality of the two activation events. In particular,
no restriction on the number of graph triangles through the site is needed.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace TripleOne
variable (A : C.TripleOne S e f g r t) (K : C.BlockKit)
include A h

include hi
theorem light_local21 (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    ∃ (R : C.TicketSite S) (Y : C.MarkBuy), R.DuoRoles ∧ (∀ σ, Cut.Reads 12 (Y true σ)) ∧
      markBill (C := C) Y + R.fee ≤ 339/4 ∧
      ∀ b σ c T e k, C.Incidence S T e k → ¬C.Dispensable S T → ¬K.secured b σ c T →
        Disjoint T (Y b σ c) → R.Due T b c := by
  obtain ⟨p,B⟩ := A.first.basic.primary
  obtain ⟨a,H⟩ := A.mid.basic.primary
  obtain ⟨q,d,hq,ht,hf⟩ := A.addition h J
  have hL : ∀ T ∈ ({{f,q,t}} : Finset (Edges V)), C.LightEligible S T := by
    intro T hu
    obtain rfl := mem_singleton.mp hu
    exact ⟨f,A.left,mem_exteriorBases.mpr ⟨by rw [hf];simp,_,by simp,A.mid.basic.1⟩,
      A.no_first_spoke h hb⟩
  obtain ⟨R,_,hr,hfee,hD⟩ := TicketSite.light_receipt h.feasible A.single hL
  obtain ⟨T,hT⟩ := id hb
  have he := eq_singleton_iff_unique_mem.mpr
    ⟨hT,fun _ hu => card_le_one.mp (A.long_limit h hi J) _ hu _ hT⟩
  obtain ⟨hT,l,b,k,hl,hk,rfl⟩ := C.mem_baseTriangles.mp hT
  have W := BlockKit.OfferedPart.two (K := K) (C.single_edge_blue h.feasible A.single A.long)
    H.trial.blue (hl.blue h.feasible) H.triangle hT (.inl H.outer) hk h.feasible
  obtain ⟨Y,hY,hread,hU⟩ := W.pair (A.light_left h K B hq ht)
  refine ⟨R,Y,hr,hread,by rw [card_singleton,Nat.cast_one] at hfee;linarith only [hY,hfee],?_⟩
  intro coin σ c T e' l' I hd hn hdis
  have hp := I.2.2.1
  have hw := I.full
  have hm := hU _ _ _ _ hn hdis
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with hp|hp|hp <;> subst e'
  · rw [A.long_list h J,he,mem_union,mem_singleton] at hw
    exact False.elim (hm (.inl (hw.imp_left (H.singleton (one_count A.single A.long A.mid)))))
  · rw [(A.short_lists h).1,hf,mem_union,mem_singleton] at hw
    rcases hw with hw|rfl
    · exact False.elim (hm (.inr (.inl (B.singleton (one_count A.single A.left A.first) hw))))
    cases coin
    · exact False.elim (hm (.inr (.inr ⟨rfl,rfl⟩)))
    exact hD K σ c _ (mem_singleton_self _) hn
  rw [A.no_other_growth h J] at hw
  exact False.elim (hd (A.right_disp h J hb hw I.2.1))

end TripleOne
end
end Tuza.ColorPlan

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

include h hi
theorem fifth_local21 (A : C.TripleOne (X.entry i) e f g r t)
    (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    X.LocalMarkClaim P K D L i (339/4) := by
  obtain ⟨R,Y,hr,hread,hq,hY⟩ := A.light_local21 h hi K J hb
  let B : JointDraw V → Draw (ContactIndex V) → C.MarkBuy := fun _ _ => Y
  refine ⟨R,fun _ => X.noRequests,B,fun w s b σ c => (B w s b σ c).card,?_,?_,?_,hr.safe⟩
  · intro w s
    exact (MarkBound.exact_size (A := Y) (C := C)
      (fun σ => (hread σ).map Finset.card)).relax (by decide) (by norm_num)
  · simp_rw [X.tallyPrice_exact P (fun _ => X.noRequests) B]
    simp only [X.no_orders P,B,zero_add,Fintype.expect_const]
    have hh := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at hh
    exact hh
  intro w b σ c s T e k I hd hn ha
  exact .inr (.inl (hY b σ c T e k I hd hn ha))

theorem fifth_affordable21 (A : C.TripleOne (X.entry i) e f g r t)
    (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    X.LocalAffordable i :=
  fun K P L => (X.fifth_local21 h hi K P _ _ A J hb).mono (by norm_num)

theorem no_fifth21 (hu : i ∈ X.localClaimPending)
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t) :
    C.baseTriangles e = ∅ :=
  not_nonempty_iff_eq_empty.mp fun hb => (mem_filter.mp hu).2
    (X.fifth_affordable21 h hi A J hb)

end
end Tuza.ColorPlan.RegularIndex
