import Tuza.DuoFraction
import Tuza.MultipleNet

/-! # Reduced fees on two arms with a vacant third list -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}


include h

theorem duo_vacant_net (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (E : C.OnlySingles (X.entry i) e)
    (J : C.OnlySingles (X.entry i) f) (B : C.Primary e p r) (H : C.Primary f q s)
    (hm : ∀ w s b c T, ¬M i w s b c T) (hp : X.PartialBill K P D L i U p')
    (hu : ∀ T, T = {e,p,r} ∨ T = {f,q,s} → ¬X.SponsoredHead D M T → U true T)
    (hz : 44 + ((C.exteriorBases e).card + ((C.exteriorBases f).card : ℝ)) * (13/2) + p' ≤ q') :
    X.NetClaim K P D L M i q' := by
  have hL := (all_lights A.single A.left (E.free h.feasible A.single A.left)).union
    (all_lights A.single A.right (J.free h.feasible A.single A.right))
  rw [card_exteriorOptions A.single A.left,card_exteriorOptions A.single A.right] at hL
  obtain ⟨R,hc,hr,_,hd⟩ := TicketSite.light_receipt h.feasible A.single hL.1
  refine ⟨R,X.fixed_home K P D L M R.netFee rfl R hr (fun _ => ∅)
    (A.empty_tail h K hg).home_at hp (fun w s b c T h => (hm w s b c T h).elim) ?_ ?_⟩
  · intro σ c T t k I _ hn _
    by_cases hs : X.SponsoredHead D M T
    · exact .inr (.inr hs)
    have ht := I.2.2.1
    rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · rcases A.duo_old h.feasible I hn B with he|he
      · exact .inr (.inl (hu _ (.inl he) hs))
      exact .inl (hd K σ c T (mem_union_left _ he) hn)
    · rcases A.swap.duo_old h.feasible I hn H with he|he
      · exact .inr (.inl (hu _ (.inr he) hs))
      exact .inl (hd K σ c T (mem_union_right _ he) hn)
    exact False.elim (notMem_empty _ (hg ▸ I.full))
  have hh := hr.net_cap
  rw [hc] at hh
  have hq := (Rat.cast_le (K := ℝ)).mpr (hh.trans (mul_le_mul_of_nonneg_right hL.2 (by norm_num)))
  simp only [card_empty,Nat.cast_zero,Fintype.expect_const]
  push_cast at hq ⊢
  linarith only [hq,hz]

theorem duo_no_assignment (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (E : C.OnlySingles (X.entry i) e)
    (J : C.OnlySingles (X.entry i) f) (B : C.Primary e p r) (H : C.Primary f q s)
    (hm : ∀ w s b c T, ¬M i w s b c T)
    (hp : X.PartialBill K P D L i (bothRequests {e,p,r} {f,q,s}) p')
    (hz : 44 + ((C.exteriorBases e).card + ((C.exteriorBases f).card : ℝ)) * (13/2) + p' ≤ q') :
    X.NetClaim K P D L M i q' :=
  X.duo_vacant_net h K P D L M A hg E J B H hm hp
    (fun _ hc _ => hc.imp (fun he => ⟨rfl,he⟩) (fun he => ⟨rfl,he⟩)) hz

include hi in
theorem duo_net_due (A : C.ShortDuo (X.entry i) e f g r s)
    (hg : C.fullTriangles g = ∅) (E : C.OnlySingles (X.entry i) e)
    (J : C.OnlySingles (X.entry i) f) (B : C.Primary e p r) (H : C.Primary f q s)
    (hm : ∀ w s b c T, ¬M i w s b c T) :
    X.NetClaim K P D L M i (44 + ((C.exteriorBases e).card + ((C.exteriorBases f).card : ℝ)) *
      (13/2) + (X.oneDue D L M i {e,p,r} + (X.oneDue D L M i {f,q,s} : ℝ))) := by
  refine X.duo_vacant_net h K P D L M A hg E J B H hm (X.join_bill K P D L
    (X.one_due h hi K P D L M A.left B.basic (E _ B.basic))
    (X.one_due h hi K P D L M A.right H.basic (J _ H.basic))) ?_ le_rfl
  intro T hT hs
  exact hT.imp (fun he => ⟨rfl,mem_singleton.mpr he,hs⟩) (fun he => ⟨rfl,mem_singleton.mpr he,hs⟩)
end RegularIndex
end
end Tuza.ColorPlan
