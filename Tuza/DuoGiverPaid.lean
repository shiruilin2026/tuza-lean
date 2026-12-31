import Tuza.DuoGiverWeak

/-! # Discounted payments for independent sites with a dispensable contact -/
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
variable (K : C.BlockKit)

include h in
private theorem unchanged_no_base (hs : {S} ∈ F) (he : e ∈ S)
    (hfull : C.fullTriangles e = C.basicTriangles e) : C.baseTriangles e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro U hu
  have hb := base_sub_full h.feasible C e hu
  rw [hfull] at hb
  obtain ⟨hu,p,d,r,hp,hr,rfl⟩ := C.mem_baseTriangles.mp hu
  obtain ⟨ht,a,ha,z,hz,ht'⟩ := C.mem_basicTriangles.mp hb
  obtain rfl := (C.basic_triangle_iff hs he ht hu ht' rfl (mem_sdiff.mp (hp.blue h.feasible)).1 hz).mpr rfl
  rw [ht'] at ht
  obtain rfl := partner_of_same_red ht hu
  obtain ⟨i,hi,hm,_⟩ := hp
  exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr ⟨i,C.ordinary hi,hm⟩)

include h hi in
theorem IndependentList.of_gives (W : C.IndependentList S)
    (hs : {S} ∈ F) (I : C.Incidence S T p k)
    (H : C.BasicKey p k) (hd : C.Dispensable S T) :
    ∃ f g r, C.ShortDuo S p f g r r ∧ ∀ a ∈ S, ∀ d, ¬C.ExteriorOption a d := by
  obtain ⟨κ,_,hb⟩ := dispense_bases h hi hs I hd
  have force {a} (ha : a ∈ S) (hc : C.baseTriangles a = ∅) : a = p := by
    by_contra hn
    obtain ⟨b,d,r,J,_,hr,ht⟩ := hb ⟨a,ha⟩ hn
    exact notMem_empty _ (hc ▸ (C.mem_baseTriangles.mpr ⟨ht,b,d,r,J,hr,rfl⟩))
  cases W with
  | three A hf hg _ _ =>
    exact (A.fg ((force A.left (unchanged_no_base h hs A.left hf)).trans
      (force A.right (unchanged_no_base h hs A.right hg)).symm)).elim
  | spoke D B he hz =>
    exact (D.ef ((force D.left (unchanged_no_base h hs D.left he)).trans
      (force D.right (D.spoke_unchanged h B hz).1).symm)).elim
  | empty D hg _ =>
    obtain ⟨_,P,κ,hP,_⟩ := hd
    exact (notMem_empty _ (hg ▸ (hP.2 ⟨_,D.third⟩).full)).elim
  | common D ho =>
    have hp := I.2.2.1
    rw [D.face h,mem_insert,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨_,_,_,D,ho⟩
    · exact ⟨_,_,_,D.swap,ho⟩
    exact (D.no_third H).elim

include h hi in
theorem ShortDuo.dispensed_price (D : C.ShortDuo S e f g r r)
    (ho : ∀ a ∈ S, ∀ d, ¬C.ExteriorOption a d)
    (ht : T ∈ C.basicTriangles e) (hd : C.Dispensable S T) :
    SelfPaid K S (135/2) := by
  obtain ⟨B,hB,hc⟩ := D.marks_only h hi K ho
  obtain ⟨hr,b,_,hu⟩ := D.second.basic
  let Y c := if act f b c then ({r} : Edges V) else ∅
  refine ⟨fun coin σ c => if coin then Y c else B c σ,?_,?_⟩
  · have he (c) : ((Y c).card : ℚ) = Credits.bit (act f b c) := by
      by_cases hp : act f b c <;> simp [Y,hp]
    simp only [markBill,↓reduceIte,Bool.false_eq_true,he,Fintype.expect_const]
    have hh : (𝔼 c, Credits.bit (act f b c)) = 1/4 := Requests.activation hu
    refine le_trans (b := ((135/2 : ℚ) : ℝ)) (Rat.cast_le.mpr ?_) (by norm_num)
    linarith only [hh,hc]
  rintro (_|_) σ c U p t I hnd hn
  · exact hB c σ U p t I.2.2.1 I hn
  have H := (I.at_outer h.feasible hn).1.resolve_right (ho _ I.2.2.1 _)
  have hp := I.2.2.1
  rw [D.face h,mem_insert,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · have he : U = T := card_le_one.mp D.count_first.le _ (I.basic H) _ ht
    exact (hnd (he.symm ▸ hd)).elim
  · obtain rfl := D.second.iff.mp H
    obtain ⟨hm,ha⟩ := I.old_hit hu hr hn
    exact not_disjoint_iff.mpr ⟨_,hm,by simp [Y,ha]⟩
  exact (D.no_third H).elim

namespace RegularIndex
variable (X : C.RegularIndex)
include h hi

theorem giver_independent_cost (hu : i ∈ X.givers) (hout : i ∉ X.outsiders X.paidSitesAll) :
    SelfPaid K (X.entry i) (135/2) := by
  have hw := (mem_filter.mp (X.giver_paid h hi hu hout)).2
  obtain ⟨_,_,T,f,k,I,H,hd⟩ := mem_filter.mp hu
  obtain ⟨_,_,_,D,ho⟩ := hw.of_gives h hi (X.entry_single i) I H hd
  exact D.dispensed_price h hi K ho (I.basic H) hd

end RegularIndex
end
end Tuza.ColorPlan
