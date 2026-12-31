import Tuza.PairCross

/-! # Exchange with one internal tip on a cross pair (§5)

The witness cyx is internal, and uses only one edge of the removed
singles. The other three demands are outside this witness. Their tips
can be external and need differ only on consecutive demands.
-/

namespace Tuza.ColorPlan.PairFrame
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {E : Finset (Sym2 V)} {a b c x y u v t : V} {k : Sym2 V}
    (M : C.PairFrame E a b c x y) (h : IsOptimal (triangles G) F)
include M

theorem cross_pack {H : GroupFamily (Sym2 V)}
    (h₀ : AtDemand G H (pairGroups a b c x y) b x u) (t₀ : u ∉ ({a,b,c,x,y} : Finset V))
    (h₁ : AtDemand G H (pairGroups a b c x y) a x v) (t₁ : v ∉ ({a,b,c,x,y} : Finset V))
    (h₂ : AtDemand G H (pairGroups a b c x y) a y t) (t₂ : t ∉ ({a,b,c,x,y} : Finset V))
    (h₃ : AtDemand G H (pairGroups a b c x y) c y x)
    (h₀₁ : u ≠ v) (h₁₂ : v ≠ t) :
    ∃ Q, Prepared G H (pairGroups a b c x y) {tri a b c} Q 4 := by
  have hn := M.nodup
  simp at hn
  have ma : a ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y} : Finset V) := by simp
  have habc := on_triangle ma mb mc
  have hcyx := on_triangle mc my mx
  have hd : Disjoint (tri c y x) (tri a b c) := by
    simp only [tri_edges,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hq : Prepared G H (pairGroups a b c x y) {tri a b c} ∅ 0 := .empty
  have hq := hq.add h₃ (by simpa using hd) (by simp)
  have hq := hq.add h₀ (by
    simp only [mem_singleton,forall_eq]
    exact outside_clear t₀ habc (by simp only [tri_edges,mem_insert,mem_singleton,Sym2.eq_iff]
                                    grind only)) (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact outside_clear t₀ hcyx (by simp only [tri_edges,mem_insert,mem_singleton,Sym2.eq_iff]
                                    grind only))
  have hq := hq.add h₁ (by
    simp only [mem_singleton,forall_eq]
    exact outside_clear t₁ habc (by simp only [tri_edges,mem_insert,mem_singleton,Sym2.eq_iff]
                                    grind only)) (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨outside_separate ma mx mb mx t₁ t₀ ?_ (.inl h₀₁.symm),outside_clear t₁ hcyx ?_⟩
    · rw [ne_eq,Sym2.eq_iff]; grind only
    · simp only [tri_edges,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h₂ (by
    simp only [mem_singleton,forall_eq]
    exact outside_clear t₂ habc (by simp only [tri_edges,mem_insert,mem_singleton,Sym2.eq_iff]
                                    grind only)) (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨outside_separate ma my ma mx t₂ t₁ ?_ (.inl h₁₂.symm),
      outside_separate ma my mb mx t₂ t₀ ?_ (.inr (by grind only)),outside_clear t₂ hcyx ?_⟩
    · rw [ne_eq,Sym2.eq_iff]; grind only
    · rw [ne_eq,Sym2.eq_iff]; grind only
    · simp only [tri_edges,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  exact ⟨_,hq⟩

variable (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (hcx : s(c, x) ∈ G.edgeSet) (hr : C.Tag s(c, x) k)
    (hbx : Two (C.HasBasicTip b x)) (hax : Two (C.HasBasicTip a x))

include h hinj L hcx hr hbx hax

/-- Any two different basic choices on the left avoiding c suffice. -/
theorem cross_choices (hu : C.HasBasicTip b x u) (hv : C.HasBasicTip a x v)
    (huc : u ≠ c) (hvc : v ≠ c) (huv : u ≠ v) : False := by
  obtain ⟨hw,hlong⟩ := M.right_fan h hinj L hcx hr
  obtain ⟨t,ht,htv,_⟩ := hlong.avoid v x
  have hn := M.nodup
  simp at hn
  obtain ⟨h₀,t₀⟩ := M.cross_ready h hbx hax hw (by simp [tri]) hu
    (by rw [Sym2.mem_iff]; grind only) (.inl huc)
  obtain ⟨h₁,t₁⟩ := M.cross_ready h hbx hax hw (by simp [tri_edges]) hv
    (by rw [Sym2.mem_iff]; grind only) (.inl hvc)
  obtain ⟨h₂,t₂⟩ := M.cross_ready h hbx hax hw (by simp [tri_edges]) ht
    (by rw [Sym2.mem_iff]; grind only) (.inr (by rw [Sym2.mem_iff]; grind only))
  obtain ⟨_,hq⟩ := M.cross_pack h₀ t₀ h₁ t₁ h₂ t₂ (M.cross_contact h hw) huv htv.symm
  exact M.contradiction_of_prepared h sdiff_subset hq

theorem no_pair_cross (hthree : Three (C.HasBasicTip b x) ∨ Three (C.HasBasicTip a x)) :
    False := by
  rcases hthree with hthree|hthree
  · obtain ⟨v,hv,hvc⟩ := hax.avoid c
    obtain ⟨u,hu,huc,huv⟩ := hthree.avoid c v
    exact M.cross_choices h hinj L hcx hr hbx hax hu hv huc hvc huv
  · obtain ⟨u,hu,huc⟩ := hbx.avoid c
    obtain ⟨v,hv,hvc,hvu⟩ := hthree.avoid c u
    exact M.cross_choices h hinj L hcx hr hbx hax hu hv huc hvc hvu.symm

end Tuza.ColorPlan.PairFrame
