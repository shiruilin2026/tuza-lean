import Tuza.DuoManyGrowth

/-! # Sites with multiple dispensable basic contacts belong to the outside set -/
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
theorem ThirdGrowth.no_fan (A : C.ThirdGrowth S e f g r)
    (k l : Sym2 V) : ¬ C.FanWitness S k l := by
  intro W
  by_cases hk : g = k
  · subst k
    obtain ⟨_,hT⟩ := card_pos.mp (show 0 < (C.basicTriangles g).card from
      lt_of_lt_of_le (by decide : 0 < 3) W.long_length)
    obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp hT
    exact A.empty _ ⟨hr,_,hp,ht⟩
  exact A.empty _ (W.short_data h A.last hk).2

include h hi in
theorem ManyDisp.is_weak (hs : {S} ∈ F) (H : C.ManyDisp S) : C.Weak S := by
  by_cases hn : S ∈ C.scarceSites
  · exact (mem_filter.mp hn).2.1
  obtain ⟨_,_,_,_,A⟩ := H.growth h hi hs hn
  refine ⟨hs,?_,A.no_fan h⟩
  obtain ⟨_,_,_,_,_,_,_,⟨_,P,κ,hP,_⟩,_⟩ := H
  intro a ha U
  exact (U.exclusion h hi).2 ⟨_,(hP.2 ⟨_,ha⟩).any⟩

include h in
theorem ManyDisp.no_independent (hs : {S} ∈ F) (H : C.ManyDisp S) :
    ¬C.IndependentList S := by
  obtain ⟨e,he,hd⟩ := H
  have A : At C S e := ⟨hs,he,hd⟩
  obtain ⟨r,s,R,U,hne⟩ := A.long
  have hwidth : 2 ≤ (C.basicTriangles e).card := C.two_basic_iff hs he |>.mp A.long
  have small {a b d k l} (D : C.ShortDuo S a b d k l) : False := by
    rw [D.different_face h,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · rw [D.count_first] at hwidth
      omega
    · rw [D.swap.count_first] at hwidth
      omega
    rw [D.gap,card_empty] at hwidth
    omega
  intro W
  cases W with
  | three D _ _ _ _ =>
    have heq := eq_of_subset_of_card_le
      (insert_subset D.long (insert_subset D.left (singleton_subset_iff.mpr D.right)))
      (by rw [triangles_triple G _ ((h.feasible.valid _ D.single).subset (mem_singleton_self _)),
        card_insert_of_notMem (by simp [D.ef,D.eg]),card_pair D.fg])
    rw [←heq,mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact hne ((D.mid.iff.mp R).trans (D.mid.iff.mp U).symm)
    · exact hne ((D.first.iff.mp R).trans (D.first.iff.mp U).symm)
    exact hne ((D.second.iff.mp R).trans (D.second.iff.mp U).symm)
  | spoke D _ _ _ => exact small D
  | empty D _ _ => exact small D
  | common D _ => exact small D

namespace RegularIndex
variable (X : C.RegularIndex)
include h hi

theorem many_disp_outside (H : C.ManyDisp (X.entry i)) (hn : X.entry i ∉ C.scarceSites) :
    i ∈ X.outsiders X.paidSitesAll := by
  have hs := X.entry_single i
  have hw := H.is_weak h hi hs
  refine mem_filter.mpr ⟨?_,?_⟩
  · refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩,?_⟩
    · intro hm
      obtain ⟨_,e,he,Y⟩ := mem_filter.mp hm
      exact hw.2.1 e he Y
    · intro hg
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp hg
      obtain ⟨f,Y⟩ := X.in_class.mp hr
      exact hw.2.2 f r Y
    intro hm
    exact hw.2.2 _ _ (X.moveLong_ok ⟨i,hm⟩)
  rw [paidSitesAll,X.main_eq,pooled,mem_union,mem_union,mem_union]
  rintro (((hY|hK)|hs')|hI)
  · obtain ⟨_,_,a,x,y,u,_,_,he,hf,B,_⟩ := mem_filter.mp hY
    exact hw.2.2 _ s(a,u) ⟨hs,_,_,_,_,he,hf,rfl,B⟩
  · obtain ⟨_,_,_,_,m,_,_,_,K⟩ := mem_filter.mp hK
    have hm : m ∈ X.entry i := by rw [K.face]; simp
    obtain ⟨_,_,_,_,_,_,_,⟨_,P,κ,hP,_⟩,_⟩ := H
    exact notMem_empty _ (K.empty ▸ (hP.2 ⟨_,hm⟩).full)
  · exact hn hs'
  exact H.no_independent h hs (mem_filter.mp hI).2

end RegularIndex
end
end Tuza.ColorPlan
