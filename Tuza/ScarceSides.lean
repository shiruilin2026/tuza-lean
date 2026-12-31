import Tuza.ScarceX

/-! # Reserves on the two empty basic lists of type X -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


theorem full_cases (ht : T ∈ C.fullTriangles e) :
    (∃ k, C.PlainKey e k) ∨ T ∈ C.baseTriangles e := by
  obtain ⟨ht,a,ha,r,hr,rfl⟩ := C.mem_fullTriangles.mp ht
  by_cases hb : a ∈ bases (F \ C.B)
  · obtain ⟨b,hb,hf⟩ := mem_biUnion.mp hb
    have hs := C.released_base hb ha hf
    obtain ⟨d,hd,_⟩ := C.input _ hs
    exact .inr (C.mem_baseTriangles.mpr ⟨ht,a,d,r,⟨_,hs,hf,hd⟩,hr,rfl⟩)
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  exact .inl ⟨k,a,mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,hb⟩,r,hk,hr,ht⟩

theorem base_sub_full (hf : IsFeasible (triangles G) F) (C : ColorPlan G F) (e : Sym2 V) :
    C.baseTriangles e ⊆ C.fullTriangles e := by
  intro T ht
  obtain ⟨ht,a,d,r,hc,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  exact C.mem_fullTriangles.mpr ⟨ht,a,hc.blue hf,r,hr,rfl⟩

theorem full_of_no_plain (hf : IsFeasible (triangles G) F)
    (hn : ∀ k, ¬ C.PlainKey g k) : C.fullTriangles g = C.baseTriangles g :=
  Subset.antisymm (fun _ ht => (full_cases ht).resolve_left (fun ⟨_,hp⟩ => hn _ hp))
    (base_sub_full hf _ _)

theorem full_of_outer (hf : IsFeasible (triangles G) F)
    (hn : ∀ k, ¬ C.PlainKey g k) (hc : ∀ k, C.BaseKey g k → k ∉ extended G F) :
    C.fullTriangles g = C.exteriorBases g := by
  rw [full_of_no_plain hf hn]
  refine Subset.antisymm ?_ fun _ ht => (mem_exteriorBases.mp ht).1
  intro T ht
  refine mem_exteriorBases.mpr ⟨ht,?_⟩
  obtain ⟨ht,a,d,r,ha,hr,rfl⟩ := C.mem_baseTriangles.mp ht
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  have ho := hc k ⟨_,_,_,ha,hk,hr,ht⟩
  exact ⟨r,by simp,by rwa [C.exterior_tag hk ho]⟩

namespace Scarce
variable (A : C.Scarce S f g m)
include A

theorem inner (H : C.PlainKey g q) : q ∈ extended G F := by
  by_contra hn
  obtain ⟨a,ha,r,hr,_,ht⟩ := H
  obtain rfl := C.exterior_tag hr hn
  exact A.blank g A.second A.fg.symm r ⟨hn,a,ha,ht⟩

include h

theorem reserve_limit (B : C.BasicKey f p) (Q : C.PlainKey g q)
    (H : C.BaseKey m l) (hn : p ≠ l) : q = l := by
  by_contra hne
  exact C.no_list_triple h A.single A.first A.second A.last A.fg A.fm A.gm
    B.plain Q (.inr H) (ne_of_mem_of_not_mem (A.inner Q) B.1).symm hn hne

theorem no_plain (B : C.BasicKey f p) (H : C.ExteriorOption m l) (hn : p ≠ l) :
    ∀ q, ¬ C.PlainKey g q := fun _ Q =>
  (ne_of_mem_of_not_mem (A.inner Q) H.1) (A.reserve_limit h B Q H.2 hn)

end Scarce

namespace SplitBases
variable (A : C.SplitBases S f g m k l)
    (B : C.BasicKey f p) (hk : p ≠ k) (hl : p ≠ l)
include A h B hk hl

theorem no_double (Q : C.PlainKey g q) (R : C.PlainKey m r) : False := by
  obtain rfl := A.toScarce.reserve_limit h B Q A.right hl
  obtain rfl := A.toScarce.swap.reserve_limit h B R A.left hk
  exact C.no_list_triple h A.single A.first A.second A.last A.fg A.fm A.gm
    B.plain Q R.any hl hk A.diff.symm

include hi

theorem opposite_one (Q : C.PlainKey g q) :
    C.fullTriangles m = C.baseTriangles m ∧ (C.baseTriangles m).card = 1 := by
  refine ⟨full_of_no_plain h.feasible fun _ R => A.no_double h B hk hl Q R,?_⟩
  rw [← C.card_baseKeys h A.single A.last]
  refine card_eq_one.mpr ⟨l,?_⟩
  have he := A.toScarce.reserve_limit h B Q A.right hl
  ext t
  rw [C.mem_baseKeys,mem_singleton]
  refine ⟨fun ht => ?_,fun ht => ht.symm ▸ A.right⟩
  have hpt : p ≠ t := by
    rcases A.swap.classes h hi ht with h|h <;> grind only
  exact (A.toScarce.reserve_limit h B Q ht hpt).symm.trans he

/-- With no exterior purchases use either the two short lists of
marked bases, or a crossing and the single remaining contact. -/
theorem side_counts :
    ((C.fullTriangles g).card ≤ 2 ∧ (C.fullTriangles m).card ≤ 2) ∨
    (C.fullTriangles g).card = 1 ∨ (C.fullTriangles m).card = 1 := by
  by_cases hg : ∃ q, C.PlainKey g q
  · obtain ⟨q,Q⟩ := hg
    obtain ⟨hh,hn⟩ := A.opposite_one h hi B hk hl Q
    exact .inr (.inr (hh ▸ hn))
  by_cases hm : ∃ q, C.PlainKey m q
  · obtain ⟨q,Q⟩ := hm
    obtain ⟨hh,hn⟩ := A.swap.opposite_one h hi B hl hk Q
    exact .inr (.inl (hh ▸ hn))
  rw [full_of_no_plain h.feasible (not_exists.mp hg),full_of_no_plain h.feasible (not_exists.mp hm)]
  exact .inl ⟨A.base_small h hi,A.swap.base_small h hi⟩

omit hk hi in
theorem off_outer (ho : l ∉ extended G F) :
    C.fullTriangles g = C.baseTriangles g :=
  full_of_no_plain h.feasible (A.toScarce.no_plain h B ⟨ho,A.right⟩ hl)

omit hk in
theorem two_outer (ho : k ∉ extended G F) (hp : l ∉ extended G F) :
    C.fullTriangles g = C.exteriorBases g := by
  refine full_of_outer h.feasible (A.toScarce.no_plain h B ⟨hp,A.right⟩ hl) ?_
  intro q hq
  rcases A.classes h hi hq with rfl | rfl <;> assumption

omit hl in
theorem mixed_single (ho : k ∉ extended G F)
    (hm : C.exteriorOptions m = ∅) :
    C.fullTriangles m = C.baseTriangles m ∧ (C.baseTriangles m).card = 1 := by
  refine ⟨A.swap.off_outer h B hk ho,?_⟩
  rw [← C.card_baseKeys h A.single A.last]
  refine card_eq_one.mpr ⟨l,?_⟩
  ext t
  rw [C.mem_baseKeys,mem_singleton]
  refine ⟨fun ht => ?_,fun ht => ht.symm ▸ A.right⟩
  rcases A.swap.classes h hi ht with he|rfl
  · exact he
  exact False.elim (notMem_empty t (hm ▸ (mem_exteriorOptions.mpr (show C.ExteriorOption m t from
    ⟨ho,ht⟩))))

end SplitBases

end
end Tuza.ColorPlan

