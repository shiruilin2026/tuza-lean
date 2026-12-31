import Tuza.DuoRigidity

/-! # The possible opponents of a fee above its quoted price -/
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
variable (X : C.RegularIndex) (L : C.KLabels X.shortMembers)

open scoped Classical

def DuoOpponent (i : Fin (singleCount F)) (T : Edges V) (o : Offer) : Prop :=
  ¬C.Dispensable (X.entry i) T ∧ ¬X.ToRegular i T ∧
  ∃ j ∈ X.outsideSites, j ≠ i ∧ ∃ f e r,
    C.PriorityJoin (X.entry j) (X.entry i) f e r ∧ T = {f,e,r} ∧
    ((9 ≤ o.price ∧ X.duoCharge i T = 18 ∧
      (C.Dispensable (X.entry j) T ∨
        (X.entry j ∈ X.mainGroup ∧
          (C.AtY (X.entry j) f ∨ (X.entry j ∈ C.scarceSites ∧ C.FanPriority (X.entry j) f))))) ∨
    ((o = .large ∧ C.DuoLarge (X.entry i) e ∨ o = .doubled ∧ C.DuoDouble (X.entry i)) ∧
      ¬C.Dispensable (X.entry j) T ∧ C.DuoProtected (X.entry j) f r ∧
      ¬shortLaw C (X.entry j) f e r ∧
      ((X.entry j ∉ X.paidSitesAll ∧ X.duoCharge i T = 9) ∨
        (X.entry j ∈ C.scarceSites ∧ C.FanPriority (X.entry j) f ∧
          C.SideMarked (X.entry j) f ∧ X.duoCharge i T = 18))))

include h

theorem duo_join_eq (J : C.PriorityJoin S (X.entry i) f e r)
    (J' : C.PriorityJoin R (X.entry i) g k t)
    (he : ({f,e,r} : Edges V) = {g,k,t}) : S = R ∧ f = g ∧ e = k ∧ r = t := by
  obtain rfl := X.join_right h J' J.second (by rw [← he]; simp)
  obtain ⟨rfl,rfl⟩ := X.join_owner h J J' he
  refine ⟨rfl,rfl,rfl,?_⟩
  have hm : r ∈ ({f,e,t} : Edges V) := by rw [← he]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hm
  exact (hm.resolve_left (ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub J.left J.first)) J.outer).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub J.right J.second)) J.outer).symm

theorem duo_facing_at (J : C.PriorityJoin (X.entry j) (X.entry i) f e r) (hji : j ≠ i)
    (H : X.FacingDisp i {f,e,r}) : C.Dispensable (X.entry j) {f,e,r} := by
  obtain ⟨l,_,hli,hm,hd⟩ := H
  have I : C.Incidence (X.entry i) {f,e,r} e r := by
    rw [insert_comm]
    exact J.flip.incidence h.feasible
  obtain rfl := X.other_unique h I hm hli (not_disjoint_iff.mpr ⟨_,by simp,J.first⟩) hji
  exact hd

theorem duo_blocks_at (J : C.PriorityJoin S (X.entry i) f e r)
    (H : X.DuoBlocks i {f,e,r}) :
    S ∈ X.mainGroup ∧ (C.AtY S f ∨ S ∈ C.scarceSites ∧ C.FanPriority S f) := by
  obtain ⟨_,hs,_,_,_,J',he,hP⟩ := H
  obtain ⟨rfl,rfl,rfl,rfl⟩ := X.duo_join_eq h J J' he
  exact ⟨hs,hP⟩

theorem duo_book_at (J : C.PriorityJoin S (X.entry i) f e r)
    (H : X.DuoBook i {f,e,r}) : shortLaw C S f e r := by
  obtain ⟨_,_,_,_,_,J',he,hP⟩ := H
  obtain ⟨rfl,rfl,rfl,rfl⟩ := X.duo_join_eq h J J' he
  exact hP

include hi

theorem duo_opponent (A : C.DuoDuty (X.entry i) T o) (hh : o.price < X.duoCharge i T) :
    X.DuoOpponent i T o := by
  have hlo : 4 ≤ o.price := by cases o <;> decide +kernel
  have hd : ¬C.Dispensable (X.entry i) T := by
    intro hd
    rw [duoCharge,ite_eq_left hd] at hh
    linarith
  have hr : ¬X.ToRegular i T := by
    intro hr
    rw [duoCharge,ite_eq_right hd,ite_eq_left hr] at hh
    exact not_lt_of_ge hlo hh
  refine ⟨hd,hr,?_⟩
  obtain ⟨U,hU,hne,hm⟩ := A.partner
  obtain ⟨j,rfl⟩ := (X.mem _).mp hU
  obtain ⟨e,f,r,J,rfl,hcase⟩ := A.contact h hi (X.entry_single i) hU hne hm
  rw [insert_comm] at hd hr hh hm hcase ⊢
  have hj : j ∈ X.outsideSites := mem_sdiff.mpr ⟨mem_univ _,fun hreg =>
    hr ⟨⟨j,hreg⟩,f,e,r,J.flip.common h.feasible,rfl⟩⟩
  have hji : j ≠ i := fun he => hne (congrArg X.entry he)
  refine ⟨_,hj,hji,_,_,_,J.flip,rfl,?_⟩
  have heq := show X.duoCharge i {f,e,r} = _ from
    (show X.duoCharge i {f,e,r} = (if X.FacingDisp i {f,e,r} ∨ X.DuoBlocks i {f,e,r} then 18
      else if X.Near X.paidSitesAll i {f,e,r} ∧ ¬ X.DuoBook i {f,e,r} then 0 else 9)
      by rw [duoCharge,ite_eq_right hd,ite_eq_right hr])
  rcases hcase with hp|⟨hp,hD,H⟩
  · have hc : X.FacingDisp i {f,e,r} ∨ X.DuoBlocks i {f,e,r} := by
      by_contra hn
      rw [heq,ite_eq_right hn] at hh
      split at hh <;> linarith
    exact .inl ⟨hp,heq.trans (ite_eq_left hc),
      hc.imp (X.duo_facing_at h J.flip hji) (X.duo_blocks_at h J.flip)⟩
  have hP := H.protectedAt h J.flip
  have hK := no_short_rule h H J.flip
  refine .inr ⟨hp,hD,hP,hK,?_⟩
  by_cases hc : X.FacingDisp i {f,e,r} ∨ X.DuoBlocks i {f,e,r}
  · have hB := hc.resolve_left fun hF => hD (X.duo_facing_at h J.flip hji hF)
    obtain ⟨hs,hP'⟩ := (X.duo_blocks_at h J.flip hB).2.resolve_left hP.noFans
    exact .inr ⟨hs,hP',hP.marked hs hP',heq.trans (ite_eq_left hc)⟩
  have hN : ¬X.Near X.paidSitesAll i {f,e,r} := by
    intro hN
    have hf : ¬X.DuoBook i {f,e,r} := fun H' => hK (X.duo_book_at h J.flip H')
    rw [heq,ite_eq_right hc,ite_eq_left (And.intro hN hf)] at hh
    linarith
  exact .inl ⟨fun hs => hN ⟨_,hji,hs,hm⟩,by rw [heq,ite_eq_right hc,ite_eq_right (fun hx => hN hx.1)]⟩

end RegularIndex
end
end Tuza.ColorPlan
