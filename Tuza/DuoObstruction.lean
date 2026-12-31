import Tuza.DuoNetSelected

/-! # Where a shared exterior option permits a charge above nine -/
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


def DuoPriority (C : ColorPlan G F) (S : Edges V) (e r : Sym2 V) :=
  ∃ T ∈ C.scarceSites, ∃ g, C.PriorityJoin S T e g r ∧ C.FanPriority T g

namespace ShortDuo
variable (A : C.ShortDuo S e f g r s)
include h hi A

theorem shared_guard_left (he : 2 ≤ (C.exteriorBases e).card)
    (hf : 1 ≤ (C.exteriorBases f).card) (W : C.CommonContact S T e b t) (ht : t ∉ extended G F) :
    ¬C.Dispensable T {e,b,t} := by
  obtain ⟨_,hsub,_⟩ := A.both_grow h hi he hf
  rw [←card_exteriorOptions A.single A.left] at he
  rw [←card_exteriorOptions A.single A.right] at hf
  obtain ⟨k,hk⟩ := card_pos.mp hf
  obtain ⟨_,_,_,_,B⟩ := linked_of_exterior A.left A.right A.ef
    (mem_exteriorOptions.mp (hsub hk)) (mem_exteriorOptions.mp hk)
  obtain ⟨l,hl,hne⟩ := (option_two he).avoid k
  obtain ⟨_,_,U⟩ := hl.side A.left A.ef
  have H := (B.separate_targets h hi U hl.1 hne.symm A.single).1
  exact fun hd => W.guard_pair h hi ht hd B.main (B.side.exterior B.outer) H U.call

theorem shared_noY_left (he : 2 ≤ (C.exteriorBases e).card)
    (hf : 1 ≤ (C.exteriorBases f).card) (J : C.PriorityJoin S T e b t) : ¬C.AtY T b := by
  intro hy
  obtain ⟨_,hsub,_⟩ := A.both_grow h hi he hf
  rw [←card_exteriorOptions A.single A.right] at hf
  obtain ⟨k,hk⟩ := card_pos.mp hf
  have heq := ((hy.restrictions h hi J.flip).2.2.1 f A.right A.ef.symm).2.1 k
    (mem_exteriorOptions.mp hk).2
  exact (heq ▸ (mem_exteriorOptions.mp (hsub hk)) : C.ExteriorOption e t).not_join h J

theorem shared_noY_right (he : 2 ≤ (C.exteriorBases e).card)
    (J : C.PriorityJoin S T f b t) : ¬C.AtY T b := by
  intro hy
  have h₁ := ((hy.restrictions h hi J.flip).2.2.1 e A.left A.ef).1
  have h₂ : C.exteriorBases e ⊆ C.baseTriangles e := filter_subset ..
  have h₃ := card_le_card h₂
  omega

end ShortDuo

namespace RegularIndex
open Tuza.Requests
open scoped Classical
variable (X : C.RegularIndex)
include h hi

theorem duo_priority (A : C.Primary e p r) (he : e ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) {e,p,r})
    (hg : ∀ T b t, C.CommonContact (X.entry i) T e b t → t ∉ extended G F →
      ¬C.Dispensable T {e,b,t})
    (hy : ∀ T b t, C.PriorityJoin (X.entry i) T e b t → ¬C.AtY T b)
    (hn : 9 < X.duoCharge i {e,p,r}) :
    C.DuoPriority (X.entry i) e r := by
  have hh : C.DuoDuty (X.entry i) {e,p,r} .standard := ⟨⟨e,he,A.basic,.inl (by decide +kernel)⟩,hp⟩
  obtain ⟨_,_,j,_,_,b,y,t,J,heq,hc⟩ := X.duo_opponent h hi hh (by rwa [Offer.menu.1])
  obtain rfl := X.join_right h J he (by rw [←heq]; simp)
  have htr : t = r := by
    have ht : t ∈ ({e,p,r} : Edges V) := by rw [heq]; simp
    rw [mem_insert,mem_insert,mem_singleton] at ht
    have hp' : p ∈ occupied F := in_old_support (mem_sdiff.mp A.partner).1
    exact (ht.resolve_left (ne_of_mem_of_not_mem
      (mem_union_left _ (IsFeasible.single_sub J.right J.second)) J.outer).symm).resolve_left
      (ne_of_mem_of_not_mem (mem_union_left _ hp') J.outer).symm
  subst t
  rcases hc with ⟨_,_,hd|⟨_,hd⟩⟩|⟨hd,_⟩
  · rw [heq,insert_comm] at hd
    exact False.elim (hg _ _ _ (J.flip.common h.feasible) J.outer hd)
  · obtain ⟨hs,hp⟩ := hd.resolve_left (hy _ _ _ J.flip)
    exact ⟨_,hs,_,J.flip,hp⟩
  simp at hd

end RegularIndex
end
end Tuza.ColorPlan
