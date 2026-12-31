import Tuza.MultipleIndependentCommon

/-! # Local promises paid within the total price of the giver -/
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



include h hi


theorem independent_shape (hw : C.Weak S) (hn : S ∉ C.scarceSites)
    (hl : ¬∃ e ∈ S, 2 ≤ (C.basicTriangles e).card) :
    (∃ e f g r t, C.ShortDuo S e f g r t) ∨ (∃ e f g r t, C.TripleOne S e f g r t) := by
  obtain ⟨a,x,y,rfl,D⟩ := hw.ordered h
  have hp : C.basicSize s(a,x) ≠ 0 := by
    intro hp
    obtain ⟨_,_,_,A,_⟩ := D.scarce_cases h hi hp
    exact hn (A.in_table h hw)
  have hu : C.basicSize s(x,y) < 2 := lt_of_not_ge (fun hh => hl ⟨_,by simp [tri],hh⟩)
  have hh := D.long
  have he : C.basicSize s(x,y) = 1 := by omega
  have hf : C.basicSize s(a,x) = 1 := by omega
  have hn := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
  have e : s(x,y) ∈ tri a x y := by simp [tri]
  have f : s(a,x) ∈ tri a x y := by simp [tri]
  have g := tip_edge a x y
  have ef : s(x,y) ≠ s(a,x) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have eg : s(x,y) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have fg : s(a,x) ≠ s(a,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  have hh := D.short
  rcases (by omega : C.basicSize s(a,y) = 0 ∨ C.basicSize s(a,y) = 1) with hh|hh
  · obtain ⟨_,_,A⟩ := ShortDuo.of_counts D.single e f g ef eg fg he hf hh
    exact .inl ⟨_,_,_,_,_,A⟩
  obtain ⟨_,_,A|A|A⟩ := TripleOne.of_counts h D.single e f g ef eg fg he hf hh <;>
    exact .inr ⟨_,_,_,_,_,A⟩

theorem independent_three (A : C.TripleOne (X.entry i) e f g r t)
    (I : C.Incidence (X.entry i) T m k) (hd : C.Dispensable (X.entry i) T) :
    X.MarkClaim K P D L i (339/4) := by
  obtain ⟨κ,hκ,hb⟩ := dispense_bases h hi A.single I hd
  have hm : e ≠ m := by
    rintro rfl
    have hf := A.short_base h (hb ⟨_,A.left⟩ A.ef.symm)
    have hg := A.swap.short_base h (hb ⟨_,A.right⟩ A.eg.symm)
    exact A.fg (congrArg Subtype.val (hκ (hf.trans hg.symm)))
  obtain ⟨_,_,_,J,_⟩ := (hb ⟨_,A.long⟩ hm).as_side A.long A.ef
  by_cases hn : f = m
  · have H := hb ⟨_,A.right⟩ (hn ▸ A.fg.symm)
    rw [A.swap.short_base h H] at H
    exact X.fifth_light h hi K P D L A.swap H ⟨_,J.member⟩
  have H := hb ⟨_,A.left⟩ hn
  rw [A.short_base h H] at H
  exact X.fifth_light h hi K P D L A H ⟨_,J.member⟩

theorem independent_two (A : C.ShortDuo (X.entry i) e f g r t)
    (I : C.Incidence (X.entry i) T m k) (hk : C.BasicKey m k) (hd : C.Dispensable (X.entry i) T)
    (hn : ¬ C.IndependentList (X.entry i)) :
    X.MarkClaim K P D L i (339/4) := by
  by_cases ht : r = t
  · subst t
    have hm := I.2.2.1
    rw [A.face h,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact X.independent_common h hi K P D L A.swap hd I hk hn
    · exact X.independent_common h hi K P D L A hd I hk hn
    exact (A.no_third hk).elim
  have hg : (C.fullTriangles g).Nonempty := nonempty_iff_ne_empty.mpr fun he =>
    X.vacant_retains he A.third _ hd
  rcases A.different_cases h ht hg with H|H
  · exact X.independent_duo h hi K P D L A H hd
  exact X.independent_duo h hi K P D L A.swap H hd

theorem independent_local (hu : i ∈ X.localProviders)
    (M : Contract C) (hm : ∀ w s b c T, M i w s b c T → b = true ∧ X.Gives i T) :
    X.NetClaim K P D L M i (411/4) := by
  obtain ⟨hu,hout⟩ := mem_inter.mp hu
  by_cases hd : i ∈ X.doubleGivers
  · obtain ⟨R,Q,Y,hq,hY,hR⟩ := X.reserved_double h hi K P D L hd M hm
    exact ⟨R,Q,Y,hq.trans (by norm_num),hY,hR⟩
  by_cases hl : ∃ e ∈ X.entry i, 2 ≤ (C.basicTriangles e).card
  · exact X.independent_long h hi K P D L hu hd M hm hl
  apply X.independent_extra h hi K P D L hu hd M hm
  obtain ⟨_,hn,T,m,k,I,hk,hd⟩ := mem_filter.mp hu
  rcases independent_shape h hi (X.giver_weak h hi hu) hn hl with
    ⟨e,f,g,r,t,A⟩|⟨e,f,g,r,t,A⟩
  · refine X.independent_two h hi K P D L A I hk hd ?_
    intro hI
    obtain ⟨hf,hp⟩ := mem_filter.mp hout
    exact hp (mem_union_right _ (mem_filter.mpr
      ⟨mem_image.mpr ⟨_,mem_filter.mpr ⟨hf,fun h => hp (mem_union_left _ h)⟩,rfl⟩,hI⟩))
  exact X.independent_three h hi K P D L A I hd

end
end Tuza.ColorPlan.RegularIndex
