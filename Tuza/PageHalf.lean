import Tuza.PagePriority
import Tuza.PageOrdinary

/-! # At least half of the joint draws are safe on every long M designation -/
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
open scoped NNRat
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


theorem mean_first {α : Type*} [AddCommMonoid α] [Module ℚ≥0 α]
    (f : Order V → α) :
    (𝔼 w : JointDraw V, f w.1) = 𝔼 π, f π := by
  rw [← univ_product_univ,expect_product]
  simp

theorem mean_second {α : Type*} [AddCommMonoid α] [Module ℚ≥0 α]
    (f : PageDraw V → α) :
    (𝔼 w : JointDraw V, f w.2) = 𝔼 ρ, f ρ := by
  rw [← univ_product_univ,expect_product]
  simp

include h

theorem join_right (J : C.PriorityJoin S (X.entry i) f g r)
    (he : e ∈ X.entry i) (ht : e ∈ ({f,g,r} : Edges V)) : e = g := by
  have hef : e ≠ f := fun heq => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
    J.first (heq ▸ he)
  have her : e ≠ r := ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub J.right he)) J.outer
  rw [mem_insert,mem_insert,mem_singleton] at ht
  exact (ht.resolve_left hef).resolve_right her

theorem join_owner {f' r' : Sym2 V} (J : C.PriorityJoin S (X.entry i) f e r)
    (J' : C.PriorityJoin U (X.entry i) f' e r')
    (ht : ({f,e,r} : Edges V) = {f',e,r'}) : S = U ∧ f = f' := by
  have hf : f ∈ ({f',e,r'} : Edges V) := by rw [← ht]; simp
  have hfe : f ≠ e := fun heq => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
    J.first (heq.symm ▸ J.second)
  have hfr : f ≠ r' := ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub J.left J.first)) J'.outer
  rw [mem_insert,mem_insert,mem_singleton] at hf
  obtain rfl := hf.resolve_right (fun h => h.elim hfe hfr)
  exact ⟨singleton_injective (h.feasible.owner J.left J'.left
    (show f ∈ support {S} by simpa using J.first) (by simpa using J'.first)),rfl⟩

theorem drawn_against (J : C.PriorityJoin S (X.entry i) f e r) (A : C.AtM (X.entry i) e)
    (H : X.Delegates X.mainGroup (X.allRule L w) i {f,e,r}) :
    X.priorityRule D w.1 S f e r ∨
      (S ∈ D ∧ ∃ j ∈ books (F \ C.B), L.spoke S ∈ support j ∧ shortPage j (L.spoke S) w.2) := by
  obtain ⟨U,_,f',g,r',J',ht,hL⟩ := H
  obtain rfl := X.join_right h J' J.second (by rw [← ht]; simp)
  obtain ⟨rfl,rfl⟩ := X.join_owner h J J' ht
  rcases hL with hY|hB|⟨hK,_,hh⟩
  · exact False.elim (A.no_Y h J.flip (AtY.faces hY))
  · exact .inl hB
  exact .inr ⟨hK,hh⟩

theorem safe_draw (L : C.KLabels X.shortMembers)
    (hi' : i ∈ X.outsiders X.mainGroup) : X.FullOffer X.mainGroup (X.allRule L) i := by
  intro e T A ht
  have hei : e ∈ X.entry i := by obtain ⟨_,_,_,_,B⟩ := A; exact B.lists.long
  have heT : e ∈ T := by
    obtain ⟨_,_,_,_,_,hh⟩ := C.mem_basicTriangles.mp ht
    rw [hh]; simp
  by_cases hs : ∃ S f r, C.PriorityJoin S (X.entry i) f e r ∧ T = {f,e,r}
  case neg =>
    have hh (w) : ¬X.Delegates X.mainGroup (X.allRule L w) i T := by
      rintro ⟨S,_,f,g,r,J,rfl,_⟩
      obtain rfl := X.join_right h J hei heT
      exact hs ⟨_,_,_,J,rfl⟩
    norm_num [OpenHalf,hh,bit]
  obtain ⟨S,f,r,J,rfl⟩ := hs
  have step (p : JointDraw V → Prop) (hp : (𝔼 w, bit (p w)) = 1/2)
      (hh : ∀ w, p w → ¬X.Delegates X.mainGroup (X.allRule L w) i {f,e,r}) :
      X.OpenHalf X.mainGroup (X.allRule L) i {f,e,r} := by
    rw [OpenHalf,← hp]
    refine expect_le_expect fun w _ => ?_
    by_cases hw : p w
    · simp [hw,hh w hw]
    simp [bit,hw]
    split <;> norm_num
  by_cases hS : S ∈ X.shortMembers
  · obtain ⟨m,j,B⟩ := L.valid _ hS
    refine step (fun w => ¬shortPage j (L.spoke S) w.2) ?_ ?_
    · rw [mean_second (fun ρ => bit (¬shortPage j (L.spoke S) ρ))]
      have hh : (𝔼 ρ, bit (shortPage j (L.spoke S) ρ)) = 1/2 :=
        B.toShortSpoke.selected_half
      simp only [bit_inverse,expect_sub_distrib,Fintype.expect_const,hh]
      norm_num
    intro w hw hq
    rcases X.drawn_against h L J A hq with hp|⟨_,j',hj',ha',hh⟩
    · exact (mem_sdiff.mp hS).2 hp.1
    have he := h.feasible.owner (mem_sdiff.mp (mem_filter.mp B.book).1).1
      (mem_sdiff.mp (mem_filter.mp hj').1).1 B.spoke ha'
    exact hw (he.symm ▸ hh)
  have hef : e ≠ f := fun he => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
    J.first (he ▸ J.second)
  refine step (fun w => key w.1 e < key w.1 f) ?_ ?_
  · rw [mean_first (fun π => bit (key π e < key π f))]
    exact wins_pair hef
  intro w hw hq
  have hp := (X.drawn_against h L J A hq).resolve_right fun H => hS H.1
  obtain ⟨hi'',hout⟩ := mem_filter.mp hi'
  exact hp.2.2 i (X.further_outside hi'')
    (fun hh => hout (mem_union_right _ (mem_union_right _ hh))) hei A hw

end
end Tuza.ColorPlan.RegularIndex
