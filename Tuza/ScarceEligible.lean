import Tuza.ScarceLong

/-! # Prepayments to eligible singleton groups of K at class B -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace PriorityJoin
variable (J : C.PriorityJoin S T f p t)
    (A : C.OptionSide S f g)
    (B : C.KMember T p k m b s j)
    (hn : ¬ C.Obligation p s {f,p,t})
include h hi J A B hn

theorem original_K : C.OriginalShort T p k := by
  rcases B.extra with H|⟨a,d,r,U,hr,_⟩
  · exact H.1
  have D := B.toShortSpoke.added_giant h B.face B.gap B.second B.diff.symm ⟨_,U.member⟩
  have hst := J.not_obligated h hn
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hN⟩ := J.shape h.feasible
  obtain ⟨_,_,_,_,_,HX,_⟩ := J.merged_mixed h hi A D hN hst
  have he := (HX _ U.edge U.other _ U.member).2
  have hw : s(v,w) ∈ ({k,a,r} : Finset _) := by rw [he,eq_swap]; simp [book_sides]
  have hk := ne_of_mem_of_not_mem (mem_union_left (supplement G F)
    (IsFeasible.single_sub J.right B.second)) J.outer
  have ha := U.contact.avoid_outer J.outer
  obtain ⟨i,hi,hm⟩ := C.inBlock r hr
  have hu := zone_sub_extended (mem_filter.mp (C.sub hi)).1
    (show r ∈ C.zone i from by rw [zone,ite_eq_left hi]; exact hm)
  rw [mem_insert,mem_insert,mem_singleton] at hw
  exact False.elim (J.outer ((hw.resolve_left hk.symm).resolve_left ha.symm ▸ hu))

theorem ask_K : (C.exteriorOptions g).card = 2 ∧ C.OriginalShort T p k ∧
    (p ∈ C.sharedDuties S f g ∨ s ∈ C.exteriorOptions g) := by
  have hs := J.not_obligated h hn
  have hm := A.card_two J.left (J.short_two h hi A B.toShortSpoke hs)
  rw [← card_exteriorOptions J.left A.edge] at hm
  refine ⟨hm,J.original_K h hi A B hn,?_⟩
  rcases J.short_red h hi A B.toShortSpoke hs with H|H
  · exact .inl (mem_filter.mpr ⟨mem_univ _,T,t,J,H⟩)
  exact .inr (mem_exteriorOptions.mpr H)

end PriorityJoin

namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
include h hi

theorem no_P (A : C.PriorityP S f) : L.ask M pre S f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨_,_,B⟩ := L.valid T (L.ask_sub M pre ht)
  obtain ⟨_,J,hn⟩ := (mem_filter.mp ht).2
  exact J.not_obligated h hn (J.P_short h hi A B.toShortSpoke)

theorem no_L (A : C.PriorityL S f g r) : L.ask M pre S f = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨_,_,B⟩ := L.valid T (L.ask_sub M pre ht)
  obtain ⟨_,J,hn⟩ := (mem_filter.mp ht).2
  exact J.not_obligated h hn (J.L_short h hi A B.toShortSpoke)

variable (A : C.OptionSide S f g)
include A

theorem at_BC (ht : T ∈ L.ask M pre S f) :
    (C.exteriorOptions g).card = 2 ∧ C.OriginalShort T (L.long T) (L.short T) ∧
    (L.long T ∈ C.sharedDuties S f g ∨ L.red T ∈ C.exteriorOptions g) := by
  obtain ⟨_,_,B⟩ := L.valid T (L.ask_sub M pre ht)
  obtain ⟨_,J,hn⟩ := (mem_filter.mp ht).2
  exact J.ask_K h hi A B hn

theorem no_C (hc : 3 ≤ (C.exteriorOptions g).card) : L.ask M pre S f = ∅ :=
  eq_empty_of_forall_notMem fun _ ht => by have := (L.at_BC h hi M pre A ht).1; omega

def sharedK (S : Finset (Sym2 V)) (f g : Sym2 V) :=
  ((L.ask M pre S f).image L.long) ∩ C.sharedDuties S f g

theorem B_pay : L.pay M pre S f ≤ (L.sharedK M pre S f g).card + (2 : ℚ) := by
  let X := L.ask M pre S f
  let U := X.filter fun T => L.long T ∈ C.sharedDuties S f g
  have hp : L.pay M pre S f = X.card := by
    have hb : ∀ T ∈ X, C.priceK T (L.long T) (L.short T) = 1 :=
      fun T ht => ite_eq_left (L.at_BC h hi M pre A ht).2.1
    unfold pay
    rw [sum_congr (s₂ := X) rfl hb]
    simp
  have hu : U.card ≤ (L.sharedK M pre S f g).card := by
    have he (T) (ht : T ∈ U) : L.long T ∈ T ∧ {T} ∈ F := by
      obtain ⟨_,_,B⟩ := L.valid T (L.ask_sub M pre (mem_filter.mp ht).1)
      exact ⟨B.first,B.single⟩
    apply card_le_card_of_injOn L.long
    · intro T ht
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    intro T ht W hw heq
    exact singleton_injective (h.feasible.owner (he T ht).2 (he W hw).2
      (show L.long T ∈ support {T} by simpa using (he T ht).1)
      (by rw [heq]; simpa using (he W hw).1))
  have hv : (X \ U).card ≤ 2 := by
    by_cases hx : X.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hx]
    obtain ⟨T,hT⟩ := hx
    rw [← (L.at_BC h hi M pre A hT).1]
    refine card_le_card_of_injOn L.red ?_ ?_
    · intro W hw
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
      exact (L.at_BC h hi M pre A hw).2.2.resolve_left fun he => hn (mem_filter.mpr ⟨hw,he⟩)
    intro W hw T ht heq
    exact (M.distinct pre).1 (mem_filter.mp (mem_sdiff.mp hw).1).1
      (mem_filter.mp (mem_sdiff.mp ht).1).1 heq
  have hU : U ⊆ X := filter_subset _ _
  rw [card_sdiff_of_subset hU] at hv
  rw [hp]
  exact_mod_cast (show X.card ≤ (L.sharedK M pre S f g).card + 2 by omega)

end KLabels


end
end Tuza.ColorPlan

