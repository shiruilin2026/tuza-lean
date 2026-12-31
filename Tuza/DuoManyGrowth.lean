import Tuza.DuoManyDisp

/-! # The list lengths forced by two dispensable basic contacts -/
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

namespace ManyDisp

structure At (C : ColorPlan G F) (S : Edges V) (e : Sym2 V) : Prop where
  single : {S} ∈ F
  edge : e ∈ S
  double : ∃ T ∈ C.basicTriangles e, ∃ U ∈ C.basicTriangles e,
    T ≠ U ∧ C.Dispensable S T ∧ C.Dispensable S U

variable (D : At C S e)
include D

theorem At.long : Two (C.BasicKey e) := by
  obtain ⟨T,hT,U,hU,hne,_⟩ := D.double
  exact C.two_basic D.single D.edge (one_lt_card_iff.mpr ⟨_,_,hT,hU,hne⟩)

include h hi

omit D in
theorem off_basic (hs : {S} ∈ F) (he : e ∈ S) (hg : g ∈ S) (heg : e ≠ g)
    (ht : {e,p,r} ∈ triangles G) (hr : r ∉ extended G F)
    (hd : C.Dispensable S {e,p,r}) :
    ∃ l, C.BaseKey g l ∧ r ≠ l := by
  obtain ⟨H,P,κ,hP,i,hT⟩ := hd
  rw [←hT] at H
  obtain ⟨_,_,_,B⟩ := C.branch_at h hs hP hi i H
  have I := hP.2 i
  rw [hT] at I
  have hm := I.demand_mem
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have hif : i.val = e := hm.resolve_right (by
    rintro (hp|hp)
    · exact C.tagged_partner_out h.feasible hs he ht (.inl ⟨hr,rfl⟩) (hp ▸ i.property)
    exact hr (mem_union_left _ (IsFeasible.single_sub hs (hp ▸ i.property))))
  let j : S := ⟨g,hg⟩
  have hij : i ≠ j := fun he => heg (hif.symm.trans (congrArg Subtype.val he))
  have hri : r = κ i := C.tag_exterior hr (I.key_of_red h.feasible (by simp) (.inl hr))
  exact ⟨κ j,⟨_,_,_,B.calls j hij.symm,B.tag j,B.red j,B.eq j ▸ (hP.2 j).1⟩,
    fun h => hij (hP.1 (hri.symm.trans h))⟩

theorem At.forces (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (H : C.BasicKey f s) : C.BaseKey g s := by
  obtain ⟨T,hT,U,hU,hne,hd,hu⟩ := D.double
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp hT
  obtain ⟨hu',q,hq,t,ht',rfl⟩ := C.mem_basicTriangles.mp hU
  have aux {r p} (ht : {e,p,r} ∈ triangles G) (hp : p ∈ occupied (F \ C.B) \ bases (F \ C.B))
      (hr : r ∉ extended G F) (hd : C.Dispensable S {e,p,r}) (hne : r ≠ s) :
      C.BaseKey g s := by
    obtain ⟨l,B,hrl⟩ := off_basic h hi D.single D.edge hg heg ht hr hd
    have hs : s = l := by
      by_contra hsl
      exact C.no_list_triple h D.single D.edge hf hg hef heg hfg
        (BasicKey.plain ⟨hr,_,hp,ht⟩) H.plain (.inr B) hne hrl hsl
    exact hs ▸ B
  by_cases hn : r = s
  · subst r
    exact aux hu' hq ht' hu (by
      rintro rfl
      obtain rfl := partner_of_same_red ht hu'
      exact hne rfl)
  exact aux ht hp hr hd hn

theorem At.growth (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (H : C.BasicKey f s) : C.ThirdGrowth S e f g s := by
  have B := D.forces h hi hf hg hef heg hfg H
  have no_long : ¬ C.BasicKey e s := fun he =>
    C.exterior_pair h D.single D.edge hf hg hef heg hfg he.any H.any (.inr B) H.1
  have hf' (k) (hk : C.PlainKey f k) : k = s := by
    by_contra hn
    obtain ⟨l,hl,hlk⟩ := D.long.avoid k
    exact C.no_list_triple h D.single D.edge hf hg hef heg hfg hl.plain hk (.inr B)
      hlk (fun h => no_long (h ▸ hl)) hn
  have hg' (k) (hk : C.AnyKey g k) : k = s := by
    by_contra hn
    obtain ⟨l,hl,hlk⟩ := D.long.avoid k
    exact C.no_list_triple h D.single D.edge hf hg hef heg hfg hl.plain H.plain hk
      (fun h => no_long (h ▸ hl)) hlk (Ne.symm hn)
  refine ⟨D.single,D.edge,hf,hg,hef,heg,hfg,H,fun _ h => hf' _ h.plain,D.long,?_,?_⟩
  · intro k hk
    exact C.basic_not_base h D.single hg (hg' k hk.any ▸ hk) B
  rintro ⟨i,hi⟩
  exact H.1 (hf' _ (C.marked_key hi) ▸ C.block_subset_extended hi.1 (mem_insert_self _ _))


omit D in
theorem has_second (hs : {S} ∈ F) (H : C.ManyDisp S) (hn : S ∉ C.scarceSites) :
    ∃ e f s, At C S e ∧ f ∈ S ∧ e ≠ f ∧ C.BasicKey f s := by
  obtain ⟨e,he,hd⟩ := H
  have A : At C S e := ⟨hs,he,hd⟩
  have hb : ∃ f ∈ S, e ≠ f ∧ ∃ s, C.BasicKey f s := by
    by_contra hh
    have hempty (f) (hf : f ∈ S) (hne : f ≠ e) : C.basicTriangles f = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro T ht
      obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
      exact hh ⟨_,hf,hne.symm,_,hr,_,hp,ht⟩
    obtain ⟨T,_,_,_,_,⟨_,P,κ,hP,_⟩,_⟩ := hd
    apply hn
    refine mem_filter.mpr ⟨(h.feasible.valid _ hs).subset (mem_singleton_self _),
      ⟨hs,?_,?_⟩,?_⟩
    · intro a ha U
      exact (U.exclusion h hi).2 ⟨_,(hP.2 ⟨_,ha⟩).any⟩
    · intro f r W
      obtain ⟨g,hg,hgf⟩ := W.short_exists
      by_cases hef : e = f
      · exact hh ⟨_,hg,hef.symm ▸ hgf.symm,_,(W.short_data h hg hgf).2⟩
      have h₁ := W.long_length
      rw [hempty _ W.long_mem (Ne.symm hef),card_empty] at h₁
      omega
    intro f hf g hg hfg
    by_cases he : f = e
    · exact .inr (hempty _ hg (he ▸ hfg.symm))
    exact .inl (hempty _ hf he)
  obtain ⟨f,hf,hef,s,H⟩ := hb
  exact ⟨_,_,_,A,hf,hef,H⟩

omit D in
theorem growth (hs : {S} ∈ F) (H : C.ManyDisp S) (hn : S ∉ C.scarceSites) :
    ∃ e f g r, C.ThirdGrowth S e f g r := by
  obtain ⟨e,f,r,D,hf,hef,B⟩ := has_second h hi hs H hn
  have hsub : ¬ S ⊆ {e,f} := by
    intro hsub
    have hh := (card_le_card hsub).trans card_le_two
    rw [triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self _))] at hh
    omega
  obtain ⟨g,hg,hne⟩ := not_subset.mp hsub
  rw [mem_insert,mem_singleton,not_or] at hne
  exact ⟨_,_,_,_,D.growth h hi hf hg hef (Ne.symm hne.1) (Ne.symm hne.2) B⟩

end ManyDisp
end
end Tuza.ColorPlan
