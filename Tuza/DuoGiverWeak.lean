import Tuza.SupplyDouble

/-! # Dispensable contacts on weak lists -/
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


variable {α x y z w u v : V}


open scoped Classical

include h in
theorem FanWitness.no_short_base (A : C.FanWitness S l r) (hg : g ∈ S) (hgl : g ≠ l)
    (hm : m ∈ S) (hml : m ≠ l) (hgm : g ≠ m) (J : C.BaseKey g t) : False := by
  have hrt : r ≠ t := by
    rintro rfl
    exact C.basic_not_base h A.1 hg (A.short_data h hg hgl).2 J
  have hc : 3 ≤ (C.basicKeys l).card := by
    rw [C.card_basicKeys A.1 A.long_mem]
    exact A.long_length
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (show ¬ C.basicKeys l ⊆ {r,t} from
    fun sub => by have := (card_le_card sub).trans card_le_two; omega)
  rw [mem_insert,mem_singleton,not_or] at hz'
  exact C.no_list_triple h A.1 A.long_mem hm hg hml.symm hgl.symm hgm.symm
    (C.mem_basicKeys.mp hz).plain (A.short_data h hm hml).2.plain (.inr J) hz'.1 hz'.2 hrt

include h hi in
theorem dispense_weak (hs : {S} ∈ F) (I : C.Incidence S T f k)
    (hd : C.Dispensable S T) : C.Weak S := by
  refine ⟨hs,?_,?_⟩
  · obtain ⟨_,P,κ,hP,_⟩ := hd
    intro a ha U
    exact (U.exclusion h hi).2 ⟨_,(hP.2 ⟨_,ha⟩).any⟩
  intro l r A
  obtain ⟨κ,_,hb⟩ := dispense_bases h hi hs I hd
  have hc := triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨g,hg',m,hm',hgm⟩ := one_lt_card.mp (show 1 < (S.erase l).card by
    rw [card_erase_of_mem A.long_mem,hc]; omega)
  obtain ⟨hgl,hg⟩ := mem_erase.mp hg'
  obtain ⟨hml,hm⟩ := mem_erase.mp hm'
  by_cases hgf : g = f
  · subst f
    exact A.no_short_base h hm hml hg hgl hgm.symm (hb ⟨m,hm⟩ hgm.symm)
  exact A.no_short_base h hg hgl hm hml hgm (hb ⟨g,hg⟩ hgf)

namespace RegularIndex
variable (X : C.RegularIndex)
include h hi

theorem giver_weak (hu : i ∈ X.givers) : C.Weak (X.entry i) := by
  obtain ⟨_,_,T,f,k,I,_,hd⟩ := mem_filter.mp hu
  exact dispense_weak h hi (X.entry_single i) I hd

theorem giver_paid (hu : i ∈ X.givers) (hout : i ∉ X.outsiders X.paidSitesAll) :
    X.entry i ∈ X.independentSites := by
  have hs := X.entry_single i
  have hw := X.giver_weak h hi hu
  have he : i ∈ X.further := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩,?_⟩
    · intro hm
      obtain ⟨_,e,he,Y⟩ := mem_filter.mp hm
      exact hw.2.1 e he Y
    · intro hg
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp hg
      obtain ⟨f,Y⟩ := X.in_class.mp hr
      exact hw.2.2 f r Y
    intro hm
    exact hw.2.2 _ _ (X.moveLong_ok ⟨i,hm⟩)
  have hm : X.entry i ∈ X.paidSitesAll := by
    by_contra hh
    exact hout (mem_filter.mpr ⟨he,hh⟩)
  rw [paidSitesAll,X.main_eq,pooled,mem_union,mem_union,mem_union] at hm
  obtain ⟨_,hn,T,f,k,I,_,⟨_,P,κ,hP,_⟩⟩ := mem_filter.mp hu
  rcases hm with (((hY|hK)|hs')|hI)
  · obtain ⟨_,_,a,x,y,u,_,_,he,hf,B,_⟩ := mem_filter.mp hY
    exact (hw.2.2 _ s(a,u) ⟨hs,_,_,_,_,he,hf,rfl,B⟩).elim
  · obtain ⟨_,_,_,_,m,_,_,_,K⟩ := mem_filter.mp hK
    have hm : m ∈ X.entry i := by rw [K.face]; simp
    exact (notMem_empty _ (K.empty ▸ (hP.2 ⟨_,hm⟩).full)).elim
  · exact (hn hs').elim
  exact hI

end RegularIndex
end
end Tuza.ColorPlan
