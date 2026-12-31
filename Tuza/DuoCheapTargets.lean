import Tuza.DuoCheapFree
import Tuza.MultiplePrimeFinePaid

/-! # Recognition of the targets of an expensive opposing contact -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n b' l' s' : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
variable {α x y z w u v : V}


open Tuza.Requests
open Credits (bit)

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

theorem duo_covered_prime (H : C.DuoCoverage K (X.entry i) T) (ho : C.FreeHead T) :
    X.PrimePaid K P D L i 75 := by
  obtain ⟨R,A,hp,hr,hA⟩ := H
  refine ⟨R,fun _ => X.noRequests,fun _ _ => A,?_,?_,hr.safe⟩
  · have hh := (Rat.cast_le (K := ℝ)).mpr hp
    simpa only [ClaimCost,Fintype.expect_const,X.no_orders P,zero_add,Rat.cast_add,Rat.cast_ofNat] using hh
  intro w b σ c s U e k I hd hn hh
  rcases hA b σ c U e k I hd hn hh with ⟨rfl,rfl⟩|hu
  · exact .inl ⟨rfl,.inr ho⟩
  exact .inr (.inr (.inl hu))

include h hi

theorem duo_target (A : C.Primary e p r) (he : e ∈ X.entry i)
    (hp : SinglePartner F (X.entry i) {e,p,r})
    (hf : f ∈ X.entry i) (hfe : f ≠ e)
    (E : C.ExteriorOption e l) (U : C.ExteriorOption f k) (hkr : k ≠ r)
    (hn : 9 < X.duoCharge i {e,p,r}) :
    X.offSite {e,p,r} ∨ i ∈ X.duoOpponents ∧ C.FreeHead {e,p,r} := by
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
  have ht : {e,p,r} ∈ C.basicTriangles b := by
    rw [heq]
    exact C.mem_basicTriangles.mpr
      ⟨J.contact,e,C.single_nonbase h.feasible J.right J.second,_,J.outer,rfl⟩
  have give (hs : X.entry j ∈ C.scarceSites) (hP : C.FanPriority (X.entry j) b) :
      i ∈ X.duoOpponents ∧ C.FreeHead {e,p,r} :=
    ⟨mem_filter.mpr ⟨mem_univ _,j,_,_,_,_,_,_,J.flip,hs,hf,hfe,U,hkr,E,hP⟩,
      _,_,J.left,J.first,.inl hs,ht⟩
  rcases hc with ⟨_,_,hd|⟨_,hd⟩⟩|⟨hd,_⟩
  · have I : C.Incidence (X.entry j) {e,p,r} b r := by
      rw [heq]
      exact J.incidence h.feasible
    by_cases hs : X.entry j ∈ C.scarceSites
    case neg =>
      have hgj : X.Gives j {e,p,r} := ⟨_,_,I,J.basic h.feasible,hd⟩
      have hj : j ∈ X.reserveSites :=
        mem_sdiff.mpr ⟨mem_univ _,fun hj => (mem_filter.mp hj).2 _ hd⟩
      exact .inl ⟨j,mem_filter.mpr ⟨hj,hs,_,hgj⟩,hgj⟩
    obtain ⟨κ,_,hb⟩ := dispense_bases h hi J.left I hd
    have hcard := triangles_triple G _ ((h.feasible.valid _ J.left).subset (mem_singleton_self _))
    obtain ⟨a,ha,m,hm,ham⟩ := one_lt_card.mp (show 1 < ((X.entry j).erase b).card by
      rw [card_erase_of_mem J.first,hcard]; omega)
    obtain ⟨hab,ha'⟩ := mem_erase.mp ha
    obtain ⟨hmb,hm'⟩ := mem_erase.mp hm
    exact .inr (give hs (.both ha' hm' hab hmb ham
      (hb ⟨_,ha'⟩ hab) (hb ⟨_,hm'⟩ hmb)))
  · rcases hd with hY|⟨hs,hP⟩
    · exact False.elim (hkr (((hY.restrictions h hi J).2.2.1 f hf hfe).2.1 k U.2))
    exact .inr (give hs hP)
  simp at hd

end RegularIndex
end
end Tuza.ColorPlan
