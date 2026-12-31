import Tuza.TripleClaim
import Tuza.OfferedPart

/-! # Closing the five-contact case by a light nomination on the added short base -/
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

theorem light_left (B : C.Primary f p r)
    (hq : C.Calls q d) (ht : {f,q,t} ∈ triangles G) :
    K.OfferedPart (fun b T => T = {f,p,r} ∨ b = false ∧ T = {f,q,t}) (69/2) 4 := by
  have hf := C.single_edge_blue h.feasible A.single A.left
  have he := triangle_subset_edges G ht (by simp : f ∈ _)
  have H : C.Trial f q := ⟨hq.blue h.feasible,_,.inl A.mid.basic.1,ht⟩
  refine BlockKit.OfferedPart.one (fun b => if b then act f p else
    fun c => act f p c ∨ act f q c) f ?_ (act_local _ _) ?_
  · simp only [↓reduceIte,Bool.false_eq_true,Tuza.Requests.activation B.triangle]
    linarith only [double_rate h.feasible he B.trial H]
  rintro (_|_) σ c T hn (hT|⟨h₁,hT⟩) <;> subst T
  · exact ⟨by simp,.inl (BlockKit.unpaid_act hn hf B.trial.blue)⟩
  · exact ⟨by simp,.inr (BlockKit.unpaid_act hn hf H.blue)⟩
  · exact ⟨by simp,BlockKit.unpaid_act hn hf B.trial.blue⟩
  contradiction

include hi
theorem light_payment (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    ∃ (R : C.TicketSite S) (Y : C.MarkBuy), R.DuoRoles ∧ markBill (C := C) Y + R.fee ≤ 339/4 ∧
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
  obtain ⟨Y,hY,_,hU⟩ := W.pair (A.light_left h K B hq ht)
  refine ⟨R,Y,hr,by rw [card_singleton,Nat.cast_one] at hfee;linarith only [hY,hfee],?_⟩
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
theorem fifth_light (A : C.TripleOne (X.entry i) e f g r t)
    (J : C.BaseKey f t) (hb : (C.baseTriangles e).Nonempty) :
    X.MarkClaim K P D L i (339/4) := by
  obtain ⟨R,Y,hr,hq,hY⟩ := A.light_payment h hi K J hb
  refine X.claim_mark K P D L (X.finish_bill K P D L R hr.safe Y
    (X.empty_bill K P D L i) (fun b σ c T l k I hd hn ha => .inl (hY b σ c T l k I hd hn ha)) ?_)
  have hh := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hh
  simpa only [add_zero] using hh

end
end Tuza.ColorPlan.RegularIndex
