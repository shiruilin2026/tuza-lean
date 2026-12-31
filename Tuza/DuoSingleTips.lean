import Tuza.MultiplePay
import Tuza.LateRow

/-! # Inactivating all other exterior contacts while buying a single shared red -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


open Credits (bit halfPow)
open scoped Classical

def soloTips (C : ColorPlan G F) (u x : V) :=
  univ.filter fun z => ∃ a ∈ C.blue, ∃ r ∉ extended G F,
    {s(u,x),a,r} ∈ triangles G ∧ z ∈ a ∧ z ∈ r

theorem soloTips_card (C : ColorPlan G F) (u x : V) :
    (C.soloTips u x).card ≤ (C.basicTriangles s(u,x)).card + (C.exteriorBases s(u,x)).card := by
  have hsub (z) (hz : z ∈ C.soloTips u x) :
      tri u x z ∈ triangles G ∧
      tri u x z ∈ C.basicTriangles s(u,x) ∪ C.exteriorBases s(u,x) := by
    obtain ⟨_,p,hp,r,hr,ht,hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨i,j,k,he,hp',hr',heq⟩ := named_contact ht rfl
    have hij : i ≠ j :=
      (show G.Adj i j from triangle_subset_edges G ht (by rw [←he];simp : s(i,j) ∈ _)).ne
    rw [hp',Sym2.mem_iff] at hz
    rw [hr',Sym2.mem_iff] at hz'
    have hk : z = k := by grind only
    subst k
    have htri : {s(u,x),p,r} = tri u x z := by
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact heq
      exact heq.trans (tri_swap ..)
    rw [← htri]
    refine ⟨ht,?_⟩
    by_cases hb : p ∈ bases (F \ C.B)
    · obtain ⟨b,hb,hpb⟩ := mem_biUnion.mp hb
      have hrel := C.released_base hb hp hpb
      obtain ⟨d,hd,_⟩ := C.input _ hrel
      exact mem_union_right _ (mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
        ⟨ht,p,d,r,⟨b,hrel,hpb,hd⟩,.inl hr,rfl⟩,_,by simp,hr⟩)
    exact mem_union_left _ (C.mem_basicTriangles.mpr
      ⟨ht,_,mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hb⟩,_,hr,rfl⟩)
  refine (card_le_card_of_injOn (tri u x) (fun z hz => (hsub z hz).2) ?_).trans (card_union_le _ _)
  exact fun z hz _ _ he => tri_tip_inj (hsub z hz).1 he

include h in
theorem soloTips_off (hs : {S} ∈ F) (he : s(u,x) ∈ S) (hz : z ∈ C.soloTips u x) :
    ¬ OnGroup {S} z := by
  obtain ⟨_,p,_,r,hr,ht,hz,hz'⟩ := mem_filter.mp hz
  exact C.tip_outside h.feasible hs he ht (.inl ⟨hr,rfl⟩) hz hz'

def soloEvent (C : ColorPlan G F) (u v x y : V) (c : V → Bool) :=
  c u ≠ c x ∧ c v ≠ c x ∧ c y = c x ∧
  ∀ z ∈ C.soloTips u x ∪ C.soloTips v x, z ≠ y → (c z = c x ↔ s(x,z) ∈ extended G F)

theorem soloCovered {c : V → Bool} (hc : c y = c x)
    (hL : ∀ z ∈ C.soloTips u x, z ≠ y → (c z = c x ↔ s(x,z) ∈ extended G F)) :
    C.outerCovered s(u,x) c {s(x,y)} := by
  intro p hp r hr ht ha
  obtain ⟨i,j,z,he,rfl,rfl,_⟩ := named_contact ht rfl
  have hred := Trial.red_same ht ha.1 ha.2
  have hz : z ∈ C.soloTips u x := mem_filter.mpr ⟨mem_univ _,_,hp,_,hr,ht,by simp,by simp⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hy : z = y := by
      by_contra hn
      exact hr ((hL z hz hn).mp (by simp at hred; exact hred.symm))
    subst z
    simp
  have heq : c z = c x := by
    by_cases hy : z = y
    · exact hy ▸ hc
    exact (hL z hz hy).mpr (mem_union_left _ (in_old_support (mem_sdiff.mp hp).1))
  have hh := ha.2
  simp [heq] at hh

end
end Tuza.ColorPlan
