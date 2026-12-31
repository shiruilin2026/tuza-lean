import Tuza.Direct16Permits
import Tuza.Draft21Duty
import Tuza.MultiplePriority

/-! ## §16. The price of an individual designation from its opposite edge

A price above nine is needed only when every exterior option on
the other arm has the same red, or the opposite is dispensable. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


def sameRed16 (C : ColorPlan G F) (S : Edges V) (f r : Sym2 V) : Prop :=
  ∀ ⦃e t⦄, e ∈ S → e ≠ f → C.ExteriorOption e t → t = r

theorem sameRed16.of_rigid (H : C.DuoRigid S f r) : sameRed16 C S f r :=
  fun _ _ he hne => H.fixed_color he hne

theorem sameRed16.no_two (H : sameRed16 C S f r) (he : e ∈ S) (hne : e ≠ f) :
    ¬Two (C.ExteriorOption e) := by
  rintro ⟨a,b,ha,hb,hab⟩
  exact hab ((H he hne ha).trans (H he hne hb).symm)

theorem single_short16 (ht : T ∈ A.ask16) (hb : T ∈ C.basicTriangles A.short)
    (hd : Disjoint (C.basicTriangles A.long) (C.basicTriangles A.short)) : A.single16 := by
  by_contra hs
  have hsub : A.ask16 ⊆ C.basicTriangles A.long := by
    unfold ask16
    simp only [hs,and_false,↓reduceIte]
    split_ifs <;> first | exact empty_subset _ | exact Subset.rfl | exact sdiff_subset
  exact disjoint_left.mp hd (hsub ht) hb

theorem not_paired16 (hl : 39/4 ≤ A.limit16 T) : ¬A.paired16 T := by
  rintro ⟨hj,ht⟩
  have hr : A.limit16 T = 9 := by
    unfold limit16
    simp [hj.1,hj.2]
  rw [hr] at hl
  norm_num at hl

theorem bare16 : ∀ k ∈ X.entry i, k ≠ A.long → k ≠ A.short → C.basicTriangles k = ∅ := by
  intro k hk h₁ h₂
  rw [A.atSite,book_sides,mem_insert,mem_insert,mem_singleton] at hk
  exact (hk.resolve_right fun hh => hh.elim h₂ h₁).symm ▸ A.sizes.gap

variable (J : C.PriorityJoin (X.entry i) S f g r)
include h J
theorem join16 : A.demand16 {f,g,r} = f :=
  A.demand_eq16 h J.first ((J.incidence h.feasible).basic (J.basic h.feasible))

omit h in
theorem key16 (ht : {f,g,r} ∈ A.mates16) : C.BasicKey A.short r := by
  obtain ⟨_,t,ht,hk⟩ := mem_filter.mp ht
  rw [mem_insert,mem_insert,mem_singleton] at ht
  have htr := (ht.resolve_left (ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub J.left J.first)) hk.1).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub J.right J.second)) hk.1).symm
  exact htr ▸ hk

omit J in
theorem ask_single16 (ht : T ∈ A.ask16) : SinglePartner F (X.entry i) T := by
  rcases mem_union.mp (A.ask_local16 ht) with ht'|ht'
  · exact A.haveLong h ht'
  exact A.single_short16 ht ht' (A.sides_disjoint h) T ht'

include hi

theorem no_x16 (H : sameRed16 C (X.entry i) f r) : A.x16 = 0 := by
  obtain ⟨hf,hg,hne⟩ := A.arms h
  rw [x16,←card_exteriorOptions J.left hf,card_eq_zero]
  refine eq_empty_of_forall_notMem fun t ht => ?_
  have hl := mem_exteriorOptions.mp ht
  have hs := mem_exteriorOptions.mp (A.sizes.shared_options h hi ht)
  rcases A.side16 (J.incidence h.feasible) with rfl|rfl
  · obtain rfl := H hf hne.symm hl
    exact hs.not_join h J
  obtain rfl := H hg hne hs
  exact hl.not_join h J

theorem twelve16 (ht : {f,g,r} ∈ A.ask16) (H : sameRed16 C (X.entry i) f r) :
    A.limit16 {f,g,r} = 12 := by
  have hx := A.no_x16 h hi J H
  have hb := (J.incidence h.feasible).basic (J.basic h.feasible)
  rcases A.side16 (J.incidence h.feasible) with rfl|rfl
  · have hs := A.single_short16 ht hb (A.sides_disjoint h)
    simp [limit16,hs,hx,hb]
  have hy : A.y16 ≤ 1 := by
    by_contra! hh
    have ho : 2 ≤ (C.exteriorOptions A.short).card := by
      rw [card_exteriorOptions J.left (A.arms h).2.1]
      exact hh
    exact H.no_two (A.arms h).2.1 (A.arms h).2.2 (option_two ho)
  have hn : A.y16 ≠ 2 := by omega
  by_cases hs : A.single16
  · simp [limit16,hs,hx,hy]
  have hu : {A.long,g,r} ∉ A.mates16 := by
    intro hm
    have h₁ : A.y16 = 1 := by
      by_contra hh
      have hu : A.ask16 ⊆ C.basicTriangles A.long \ A.mates16 := by
        unfold ask16
        simp only [hs,and_false,hh,↓reduceIte]
        split_ifs <;> first | exact empty_subset _ | exact Subset.rfl
      exact (mem_sdiff.mp (hu ht)).2 hm
    have ho : (C.exteriorOptions A.short).card = 1 := by
      rw [card_exteriorOptions J.left (A.arms h).2.1]; exact h₁
    obtain ⟨t,he⟩ := card_pos.mp (show 0 < (C.exteriorOptions A.short).card by omega)
    have hopt := mem_exteriorOptions.mp he
    obtain rfl := H (A.arms h).2.1 (A.arms h).2.2 hopt
    exact C.basic_not_base h J.left (A.arms h).2.1 (A.key16 J hm) hopt.2
  simp [limit16,hs,hu,hn]

theorem guard16 (ht : {f,g,r} ∈ A.ask16) (H : C.Dispensable S {f,g,r}) :
    43/4 ≤ A.limit16 {f,g,r} := by
  have hb := (J.incidence h.feasible).basic (J.basic h.feasible)
  have W := J.common h.feasible
  rcases A.side16 (J.incidence h.feasible) with rfl|rfl
  · have hs := A.single_short16 ht hb (A.sides_disjoint h)
    have hx : A.x16 = 0 := by
      by_contra hn
      rw [A.atSite] at W
      exact A.sizes.short_indispensable h hi (Nat.pos_of_ne_zero hn) W J.outer H
    simp [limit16,hs,hx,hb]
    norm_num
  have hy : A.y16 ≤ 1 := by
    by_contra! hn
    rw [A.atSite] at W
    exact A.sizes.long_indispensable h hi hn W J.outer H
  have hn : A.y16 ≠ 2 := by omega
  by_cases hs : A.single16
  · have ht' := disjoint_left.mp (A.sides_disjoint h) hb
    simp only [limit16,hs,ht',hn,↓reduceIte]
    split <;> norm_num
  by_cases hm : {A.long,g,r} ∈ A.mates16
  · have hh := W.guard_shared h hi J.outer H (A.arms h).2.1 (A.arms h).2.2 (A.key16 J hm) A.bare16
    have hy : A.y16 = 0 := card_eq_zero.mpr hh
    have hu : A.ask16 ⊆ C.basicTriangles A.long \ A.mates16 := by
      unfold ask16
      have hy' : A.y16 ≠ 1 := by rw [hy]; decide
      simp only [hs,and_false,hy',↓reduceIte]
      split_ifs <;> first | exact empty_subset _ | exact Subset.rfl
    exact ((mem_sdiff.mp (hu ht)).2 hm).elim
  norm_num [limit16,hs,hm,hn]

theorem fan16 (ht : {f,g,r} ∈ A.ask16) (H : C.AtY S g) : A.limit16 {f,g,r} = 12 := by
  obtain ⟨o,x,y,u,P,Q,rfl,rfl,_,D,hne⟩ := H
  have J' : C.FanJoin o x y u P Q (X.entry i) f r :=
    ⟨D,J.left,J.first,J.outer,J.flip.contact⟩
  exact A.twelve16 h hi J ht (fun _ _ he hne' ho => J'.no_off_addition h hne he hne' ho)

theorem priorityL16 (ht : {f,g,r} ∈ A.ask16) (H : C.PriorityL S g e k) :
    A.limit16 {f,g,r} = 12 :=
  A.twelve16 h hi J ht (fun _ _ he hne ho => J.flip.force_L_red h hi H he hne ho)


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
