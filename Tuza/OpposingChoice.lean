import Tuza.RegularCapacity

/-! # A single extra request facing an ordinary choice (§13) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m e f d s k : Sym2 V} {x y z t : V} {i j : PageGroup (Sym2 V)}

theorem OrdinarySpoke.of_occupied (h : IsFeasible (triangles G) F)
    (he : e ∈ occupied (F \ C.B)) (hn : e ∉ core (F \ C.B)) : C.OrdinarySpoke e := by
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,hei,hn⟩
  rcases h.valid _ (mem_sdiff.mp hi).1 with ⟨_,_,rfl⟩|⟨_,_,_,_,hne,_,rfl⟩
  · exact False.elim (hn (mem_biUnion.mpr ⟨_,hi,by simpa using hei⟩))
  exact card_pair hne

namespace Regular
variable (L : C.Regular S m R)
include L

theorem avoid_if_no_opposite (h : IsFeasible (triangles G) F)
    (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hd : d ∉ core (F \ C.B)) (hback : d ∈ Tuza.occupied H → d ∈ Tuza.occupied (F \ C.B))
    (hn : ¬∃ f ∈ R.erase m, Tuza.Opposed (F \ C.B) d f) :
    Avoidable H (insert d (R.erase m)) := by
  have hO := h.mono (show F \ C.B ⊆ F from sdiff_subset)
  have hav : Avoidable (F \ C.B) ({d} ∪ R.erase m) := by
    refine (hO.avoid_union_iff (hO.avoid_noncore hd) (L.avoidable h)).mpr ?_
    intro i hi a ha f hf hai hfi
    obtain rfl := mem_singleton.mp ha
    by_contra hh
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    refine hn ⟨_,hf,i,hi,hai,hfi,?_⟩
    obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp hic
    have h₁ : ¬ (a ∈ p ∧ f ∈ p) := fun h' => hh ⟨p,by simp,h'⟩
    have h₂ : ¬ (a ∈ q ∧ f ∈ q) := fun h' => hh ⟨q,by simp,h'⟩
    rw [support_pair,mem_union] at hai hfi
    intro u hu
    rw [mem_insert,mem_singleton] at hu
    grind only
  rw [singleton_union] at hav
  intro i hi
  by_cases hdi : d ∈ support i
  · obtain ⟨j,hj,hdj⟩ := mem_biUnion.mp (hback (support_subset_occupied hi hdi))
    obtain rfl := ho.owner hi (hsub hj) hdi hdj
    exact hav _ hj
  obtain ⟨U,hU,hdis⟩ := L.avoid_in h ho hsub i hi
  exact ⟨_,hU,disjoint_insert_left.mpr ⟨fun hm => hdi (subset_support hU hm),hdis⟩⟩

omit L in
private theorem forced_left (L : C.BookRows x y z t i j) (h : IsOptimal (triangles G) F)
    (W : C.LooseWitness s(x,z) d s k) (hd : C.OrdinarySpoke d) (hn : d ∉ tri x y t) :
    ∃ f ∈ (tri x y t).erase s(x,y), Tuza.Opposed (F \ C.B) d f := by
  obtain ⟨_,hd',hp⟩ := C.opposite_spoke h L.single L.choice W.triangle hd W.tag L.right (L.clear k)
  have hne : d ≠ s(x,t) := fun he => hn (he.symm ▸ tip_edge _ _ _)
  have hxy := tri_distinct L.choice.triangle
  have hx : s(x,t) ≠ s(x,y) := by rw [ne_eq,Sym2.eq_iff]; grind only
  exact ⟨_,mem_erase.mpr ⟨hx,tip_edge _ _ _⟩,i,(mem_filter.mp L.choice.left).1,
    hd',L.choice.first,hp.resolve_left hne⟩

theorem witness_conflict (h : IsOptimal (triangles G) F) (he : e ∈ S) (hem : e ≠ m)
    (W : C.LooseWitness e d s k) (hd : C.OrdinarySpoke d) (hn : d ∉ R) :
    ∃ f ∈ R.erase m, Tuza.Opposed (F \ C.B) d f := by
  obtain ⟨x,y,t,i,j,rfl,rfl,A⟩ := L.choice
  obtain ⟨a,b,c,_,_,_,hs⟩ := (mem_triangles G).mp
    ((h.feasible.valid _ L.single).subset (mem_singleton_self _))
  have hx := L.unused
  rw [hs] at hx
  obtain ⟨z,hz⟩ := page_form hx
  have heq := hs.trans hz
  rw [heq] at L he
  have M := L.book_rows h A
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  rcases he.resolve_left hem with rfl|rfl
  · exact forced_left M h W hd hn
  rw [tri_swap,Sym2.eq_swap]; rw [tri_swap] at hn
  exact forced_left M.swap h W hd hn

end Regular
end Tuza.ColorPlan
