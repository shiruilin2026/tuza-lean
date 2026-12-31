import Tuza.MPriority
import Tuza.RouteConsent

/-! # Which incidences need a tails-only permission? (§14)
An exterior single partner determines an actual site. A nonregular
partner either requires this incidence or lies in the transversal case.
The latter possibility is excluded at every long M designation. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)

def FacingDisp (i : Fin (singleCount F)) (T : Edges V) :=
  ∃ j ∈ X.outsideSites, j ≠ i ∧ ¬Disjoint T (X.entry j) ∧ C.Dispensable (X.entry j) T

include h

theorem opposite_site (I : C.Incidence (X.entry i) T e k)
    (hp : SinglePartner F (X.entry i) T) :
    ∃ j, j ≠ i ∧ ∃ f r, C.CommonContact (X.entry i) (X.entry j) e f r ∧
      T = {e,f,r} ∧ C.Incidence (X.entry j) T f k := by
  obtain ⟨U,hU,hne,hm⟩ := hp
  obtain ⟨j,rfl⟩ := (X.mem _).mp hU
  obtain ⟨ht,hc,he,hb,f,hf,r,hr,htag,rfl⟩ := I
  obtain ⟨p,hp,hpU⟩ := not_disjoint_iff.mp hm
  rw [mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact False.elim (hne (congrArg X.entry (X.away h hpU he)))
  · exact ⟨j,fun heq => hne (congrArg X.entry heq),_,_,
      ⟨X.entry_single i,hU,hne.symm,he,hpU,hr,ht⟩,rfl,ht,hc,hpU,hf,e,hb,r,hr,htag,
      insert_comm _ _ _⟩
  exact False.elim (C.red_out h.feasible hr (IsFeasible.single_sub (C.single_ordinary hU) hpU))

theorem opposite_outside (I : C.Incidence (X.entry i) T e k)
    (hp : SinglePartner F (X.entry i) T) (hn : ¬X.ToRegular i T) :
    ∃ j ∈ X.outsideSites, j ≠ i ∧ ∃ f r, C.CommonContact (X.entry i) (X.entry j) e f r ∧
      T = {e,f,r} ∧ C.Incidence (X.entry j) T f k := by
  obtain ⟨j,hj,f,r,W,he,H⟩ := X.opposite_site h I hp
  exact ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hreg =>
    hn ⟨⟨j,hreg⟩,f,e,r,W.swap,he.trans (insert_comm _ _ _)⟩⟩,hj,_,_,W,he,H⟩

theorem adjacent_iff (I : C.Incidence (X.entry i) T e k)
    (hp : SinglePartner F (X.entry i) T) (hn : ¬X.ToRegular i T) :
    X.AdjacentSite i T X.outsideSites ↔ ¬ X.FacingDisp i T := by
  constructor
  · rintro ⟨j,_,hj,hD,_,_,H⟩ ⟨l,_,hl,hm,hd⟩
    obtain rfl := X.other_unique h I (X.incident_meets H) hj hm hl
    exact hD hd
  intro hd
  obtain ⟨j,hj,hji,f,_,_,_,H⟩ := X.opposite_outside h I hp hn
  exact ⟨j,hj,hji,fun hh => hd ⟨j,hj,hji,X.incident_meets H,hh⟩,f,k,H⟩

theorem eligible_iff :
    X.Eligible i ↔ (∀ ⦃T e k⦄, C.Incidence (X.entry i) T e k →
      ¬ C.Dispensable (X.entry i) T → ¬ X.FacingDisp i T) := by
  constructor
  · intro E T e k I hd
    rintro ⟨j,hj,hji,hm,hD⟩
    have hp : SinglePartner F (X.entry i) T :=
      ⟨_,X.entry_single j,fun he => hji (X.entry.injective he),hm⟩
    have hn := X.no_partner_regular h I hj hji hm
    exact (X.adjacent_iff h I hp hn).mp (E I hd hp hn) ⟨j,hj,hji,hm,hD⟩
  exact fun H _ _ _ I hd hp hn => (X.adjacent_iff h I hp hn).mpr (H I hd)

include hi

theorem M_indispensable (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e) :
    ¬ X.FacingDisp i T := by
  obtain ⟨ht,f,hf,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  rintro ⟨j,_,hj,hm,hd⟩
  obtain ⟨p,hp,hpU⟩ := not_disjoint_iff.mp hm
  have he : e ∈ X.entry i := by obtain ⟨_,_,_,_,B⟩ := A; exact B.lists.long
  rw [mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact hj (X.away h hpU he)
  · exact A.guard h hi ⟨X.entry_single _,X.entry_single _,he,hpU,hr,ht⟩ hd
  exact hr (mem_union_left _ (IsFeasible.single_sub (X.entry_single _) hpU))

theorem M_eligible (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e)
    (I : C.Incidence (X.entry i) T e k) (hp : SinglePartner F (X.entry i) T)
    (hn : ¬ X.ToRegular i T) : X.AdjacentSite i T X.outsideSites :=
  (X.adjacent_iff h I hp hn).mpr (X.M_indispensable h hi A ht)

end
end Tuza.ColorPlan.RegularIndex
