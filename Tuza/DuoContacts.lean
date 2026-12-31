import Tuza.DuoClassify
import Tuza.ScarceOrdinaryTail

/-! # Opposite demands of the prices below nine (§21) -/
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


def DuoRigid (C : ColorPlan G F) (R : Edges V) (f t : Sym2 V) :=
  (∀ k a q, C.SideContact R f k a q → q ∉ extended G F →
    (C.OrdinarySpoke a ∨ ∃ d, C.Calls a d) → q = t)

include h hi in
theorem duo_rigid (J : C.PriorityJoin S R e f t)
    (ha : C.DuoLarge S e ∨ C.DuoDouble S) :
    ¬C.Dispensable R {e,f,t} ∧ C.DuoRigid R f t := by
  rcases ha with ⟨k,g,r,s,D,he⟩|⟨α,x,y,u,v,rfl,D⟩
  · refine ⟨D.guard h hi ?_ (J.common h.feasible) J.outer,
      fun _ _ _ B hq H => D.three_side h hi he J B hq H⟩
    apply option_two
    rw [card_exteriorOptions D.single D.left]
    omega
  exact ⟨D.guard h hi J,fun _ _ _ B hq H => D.forces_red h hi J B hq H⟩

include h hi in
theorem DuoDuty.contact (A : C.DuoDuty S T o) (hs : {S} ∈ F)
    (hr : {R} ∈ F) (hne : R ≠ S) (hm : ¬ Disjoint T R) :
    ∃ e f t, C.PriorityJoin S R e f t ∧ T = {e,f,t} ∧
      (9 ≤ o.price ∨ ((o = .large ∧ C.DuoLarge S e ∨ o = .doubled ∧ C.DuoDouble S) ∧
        ¬C.Dispensable R T ∧ C.DuoRigid R f t)) := by
  obtain ⟨e,he,ht,hp⟩ := A.basic
  obtain ⟨ht,f,_,t,ho,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨p,hp',hR⟩ := not_disjoint_iff.mp hm
  rw [mem_insert,mem_insert,mem_singleton] at hp'
  rcases hp' with rfl|rfl|rfl
  · exact False.elim (hne (singleton_injective (h.feasible.owner hr hs
      (by simpa using hR) (by simpa using he))))
  · have J : C.PriorityJoin S R e p t := ⟨hs,hr,he,hR,ho,ht⟩
    refine ⟨_,_,_,J,rfl,hp.imp_right fun H => ⟨H,?_⟩⟩
    exact duo_rigid h hi J (H.imp And.right And.right)
  exact False.elim (ho (mem_union_left _ (IsFeasible.single_sub hr hR)))

namespace RegularIndex
variable (X : C.RegularIndex)

include h hi in
theorem duo_cleared (A : C.DuoDuty (X.entry i) T o) (hh : o.price < 9) :
    X.Cleared ∅ i T := by
  rintro e k I hd ⟨j,_,hne,hm,hD⟩
  obtain ⟨_,_,_,_,_,hh'⟩ := A.contact h hi (X.entry_single i) (X.entry_single j)
    (fun he => hne (X.entry.injective he)) hm
  exact False.elim ((hh'.resolve_left (not_le.mpr hh)).2.1 hD)

include h hi in
theorem duo_facing (A : C.DuoDuty (X.entry i) T o) (hh : ¬ X.Cleared ∅ i T) :
    9 ≤ o.price ∧ ∃ j, X.BasicOpposite i T j ∧ ¬ C.Dispensable (X.entry i) T := by
  refine ⟨le_of_not_gt (fun hp => hh (X.duo_cleared h hi A hp)),?_⟩
  unfold Cleared at hh
  push Not at hh
  obtain ⟨e,k,I,hd,H,_⟩ := hh
  obtain ⟨_,_,ht,_⟩ := A.basic
  obtain ⟨_,_,_,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  obtain ⟨j,hj⟩ := X.basic_opposite h I ⟨r,by simp,hr⟩ H
  exact ⟨j,hj,hd⟩

end RegularIndex
end
end Tuza.ColorPlan
