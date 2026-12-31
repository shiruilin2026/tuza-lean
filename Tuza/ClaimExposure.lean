import Tuza.ClaimRevision
import Tuza.MultipleZero

/-! # Every outstanding claim sees a released base -/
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


def Exposed (i : Fin (singleCount F)) := ∃ e ∈ X.entry i, (C.exteriorBases e).Nonempty

theorem exposed_release (H : X.Exposed i) : C.release.Nonempty := by
  obtain ⟨e,_,T,hT⟩ := H
  obtain ⟨_,_,_,_,⟨p,hp,_⟩,_⟩ := C.mem_baseTriangles.mp (mem_exteriorBases.mp hT).1
  exact ⟨p,hp⟩

include h hi

theorem opposite_calls (A : X.OppositeResidual i) :
    ∃ f g r s, C.Calls f r ∧ C.Calls g s ∧ C.Paired r s ∧ Apart f g := by
  obtain ⟨_,_,_,j,_,_,⟨_,_,⟨_,P,R,hP,_⟩,_⟩,_⟩ := A
  obtain ⟨o,_,hc,f,q,d,H⟩ := (C.structured h hi).2 _ (X.entry_single j) P R hP
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (show 1 < _ from hc.symm ▸ Nat.one_lt_two)
  have ha := (mem_erase.mp hu).1
  have hb := (mem_erase.mp hv).1
  exact ⟨_,_,_,_,H.calls _ ha,H.calls _ hb,H.paired _ ha _ hb hne⟩

omit hi in
theorem duo_exposed (hu : i ∈ X.claimPending) (A : C.ShortDuo (X.entry i) e f g r t) :
    X.Exposed i := by
  by_contra hh
  have ho : ∀ p ∈ X.entry i, ∀ a, ¬C.ExteriorOption p a := fun p hp =>
    no_exterior_count (X.entry_single i) hp (card_eq_zero.mpr
      (not_nonempty_iff_eq_empty.mp (fun hn => hh ⟨p,hp,hn⟩)))
  have hn := (X.pending_facts (X.page_pending_sub (X.claim_pending_sub hu))).2.2.1
  by_cases hg : C.fullTriangles g = ∅
  · exact hn (.empty A hg ho)
  by_cases hr : r = t
  · subst t
    exact hn (.common A ho)
  rcases A.different_cases h hr (nonempty_iff_ne_empty.mpr hg) with H|H
  · exact ho g A.third r ⟨A.first.basic.1,H⟩
  exact ho g A.third t ⟨A.second.basic.1,H⟩

theorem claim_exposed (hu : i ∈ X.claimPending) :
    X.OppositeResidual i ∨ X.Exposed i := by
  by_cases hr : X.ScarceOpposite i
  case neg => exact .inl (X.opposite_residual hr)
  rcases X.claim_obstruction h hi hu with H|⟨T,W,e,f,r,A,_⟩|
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,J,ho,_⟩|⟨⟨e,f,g,r,t,A⟩,_⟩|⟨u,v,x,he,A,hg,_⟩
  · exact .inl H
  · obtain ⟨a,ha,hW,_⟩ := A.light
    exact .inr ⟨a,ha,W,hW⟩
  · exact .inr ⟨_,J.edge,_,mem_exteriorBases.mpr ⟨J.member,_,by simp,ho⟩⟩
  · exact .inr (X.duo_exposed h hu A)
  have hc := (X.multiple_nonempty h hi he A hg hu hr).1
  exact .inr ⟨_,he.symm ▸ (A.arms h).2.1,card_pos.mp hc⟩

theorem claim_release (hu : i ∈ X.claimPending) : C.release.Nonempty := by
  rcases X.claim_exposed h hi hu with H|H
  · obtain ⟨_,_,_,_,⟨p,hp,_⟩,_⟩ := X.opposite_calls h hi H
    exact ⟨p,hp⟩
  exact X.exposed_release H

end
end Tuza.ColorPlan.RegularIndex

