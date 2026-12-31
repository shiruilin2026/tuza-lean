import Tuza.MultipleReserveMate
import Tuza.MultipleReserveCross

/-! # Counting unshared blocked long contacts against unused reserves -/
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

def matchedSites : SiteSet F :=
  univ.filter fun i => ∃ j, C.ReserveMate (X.entry i) (X.entry j)

include h hi

theorem reserve_matched_count :
    X.matchedSites.card + X.crossedReserve.card ≤ X.reserveSites.card := by
  let Q := X.reserveSites \ X.crossedReserve
  have hs (i : X.matchedSites) :
      ∃ j ∈ Q, C.ReserveMate (X.entry i) (X.entry j) := by
    obtain ⟨j,H⟩ := (mem_filter.mp i.property).2
    have hj : j ∈ X.reserveSites := by
      rw [reserveSites,X.retained_eq_claimPending h hi]
      exact mem_sdiff.mpr ⟨mem_univ _,fun hu => X.outside_scarce _
        (X.pending_smaller (X.page_pending_sub (X.claim_pending_sub hu))) H.1⟩
    exact ⟨j,mem_sdiff.mpr ⟨hj,fun hv => H.2.1
      (mem_filter.mp (X.crossed_reserve_sites hv)).2⟩,H⟩
  choose p hp hmate using hs
  have hle : X.matchedSites.card ≤ Q.card := by
    have hinj : Function.Injective (fun i : X.matchedSites => (⟨p i,hp i⟩ : Q)) := by
      intro i j he
      have hh : p i = p j := congrArg Subtype.val he
      exact Subtype.ext (X.entry.injective ((hmate i).unique h hi (X.entry_single _)
        (X.entry_single _) (hh.symm ▸ hmate j)))
    simpa using Fintype.card_le_of_injective _ hinj
  rw [show Q = _ from rfl,card_sdiff_of_subset X.crossed_reserve_sub] at hle
  have := card_le_card X.crossed_reserve_sub
  omega

theorem reserve_forced (hf : f ∈ X.entry i) (he : e ∈ X.entry i) (hene : e ≠ f)
    (hy : 2 ≤ (C.exteriorBases e).card)
    (ht : T ∈ C.basicTriangles f) (hb : X.DuoBlocks i T) (hn : i ∉ X.matchedSites) :
    ∃ b t, T = {f,b,t} ∧ {f,b,t} ∈ triangles G ∧ C.BasicKey f t ∧ C.ExteriorOption e t := by
  obtain ⟨S,_,b,g,t,J,rfl,hb⟩ := hb
  obtain ⟨_,a,_,p,_,ht⟩ := C.mem_basicTriangles.mp ht
  obtain rfl := X.join_right h J hf (by rw [ht]; simp)
  refine ⟨_,_,insert_comm ..,J.flip.contact,J.flip.basic h.feasible,?_⟩
  rcases hb with hh|⟨hs,hp⟩
  · have hh := ((hh.restrictions h hi J).2.2.1 e he hene).1
    have hl := card_le_card (show C.exteriorBases e ⊆ C.baseTriangles e from filter_subset ..)
    omega
  rw [←card_exteriorOptions J.right he] at hy
  obtain ⟨r,r',hr,hr',hne⟩ := option_two hy
  obtain ⟨_,_,A⟩ := hr.side he hene
  obtain ⟨_,_,U⟩ := hr'.side he hene
  by_contra hnt
  have hrt : r ≠ t := fun h => hnt (h ▸ hr)
  have hr't : r' ≠ t := fun h => hnt (h ▸ hr')
  obtain ⟨j,hj⟩ := (X.mem S).mp J.left
  apply hn
  refine mem_filter.mpr ⟨mem_univ _,j,?_⟩
  rw [hj]
  have W := J.flip
  generalize hz : X.entry i = R at A U W ⊢
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hw⟩ := W.shape h.feasible
  exact GuardLink.reserve_priority h hi W hw hs A U hr.1 hrt hr'.1 hr't hne hp

end
end Tuza.ColorPlan.RegularIndex
