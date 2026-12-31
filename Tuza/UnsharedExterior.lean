import Tuza.ThirdDirect
import Tuza.ScarceReductionOuter

/-! # Spoke contacts outside the K pool have an exterior base on the short demand -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R U W Z : Edges V} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets

namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r)
include A h

theorem spoke_outside (he : C.fullTriangles m = ∅) (hc : (C.baseTriangles g).card ≤ 1)
    (B : C.Primary g a r) (H : C.OrdinarySpoke a)
    (hn : ¬∃ f g m p r j, C.KMember S f g m p r j) :
    ∃ i b d t, C.Giant S f g m a r i ∧ C.SideBase S f g b d t ∧ t ∉ extended G F ∧
      C.fullTriangles g = {{g,a,r},{g,b,t}} := by
  have hs : S = {f,g,m} := by
    exact Subset.antisymm (fun _ hu => by
      rw [mem_insert,mem_insert,mem_singleton]
      exact A.location h hu) (insert_subset A.first (insert_subset A.second
        (singleton_subset_iff.mpr A.last)))
  have hm : C.basicTriangles m = ∅ := subset_empty.mp (he ▸ C.basic_sub_full m)
  have hd : C.baseTriangles m = ∅ := subset_empty.mp (he ▸ base_sub_full h.feasible C m)
  have hl : C.fullTriangles g = insert {g,a,r} (C.baseTriangles g) := by
    refine Subset.antisymm ?_ (insert_subset (C.basic_sub_full _ B.basic)
      (base_sub_full h.feasible C g))
    intro T ht
    by_cases hu : T ∈ C.basicTriangles g
    · exact mem_insert.mpr (.inl (A.short_basic B hu))
    obtain ⟨b,l,t,J,rfl⟩ := A.actual_short (mem_sdiff.mpr ⟨ht,hu⟩)
    exact mem_insert_of_mem (C.mem_baseTriangles.mpr ⟨J.triangle,_,_,_,J.call,J.red,rfl⟩)
  obtain ⟨i,hb,ha,hoff⟩ := H
  have D : C.ShortSpoke S f g a r i :=
    ⟨A.single,A.first,A.second,A.fg,hb,ha,hoff,B.outer,B.triangle,A.unique⟩
  by_cases hu : (C.baseTriangles g).Nonempty
  case neg =>
    have hg := not_nonempty_iff_eq_empty.mp hu
    have ho : C.OriginalShort S f g := by
      constructor
      · intro p hp nf ng
        obtain rfl := ((A.location h hp).resolve_left nf).resolve_left ng
        exact hm
      intro p hp nf
      rcases (A.location h hp).resolve_left nf with rfl|rfl
      · exact hg
      exact hd
    exact False.elim (hn ⟨_,_,_,_,_,_,D,hs,hm,he,.inl ⟨ho,by rw [hl,hg];rfl⟩⟩)
  obtain ⟨T,hT⟩ := hu
  have heq := eq_singleton_iff_unique_mem.mpr
    ⟨hT,fun _ hp => card_le_one.mp hc _ hp _ hT⟩
  rw [heq] at hl
  obtain ⟨ht,b,d,t,hb',hr,rfl⟩ := C.mem_baseTriangles.mp hT
  have J : C.SideBase S f g b d t := ⟨A.second,A.fg.symm,ht,hb',hr⟩
  rcases hr with ho|ho
  case inr =>
    exact False.elim (hn ⟨_,_,_,_,_,_,D,hs,hm,he,.inr ⟨_,_,_,J,ho,hl⟩⟩)
  refine ⟨i,b,d,t,⟨A.single,hs,hb,ha,hoff,B.outer,B.triangle,A.unique,A.empty,
    .inl ⟨t,(J.exterior ho).2⟩,?_⟩,J,ho,hl⟩
  rintro k ⟨b,d,t,hb,_,hr,ht⟩
  have hu := C.mem_baseTriangles.mpr ⟨ht,_,_,_,hb,hr,rfl⟩
  rw [hd] at hu
  exact False.elim (notMem_empty _ hu)

end ThirdGrowth
end
end Tuza.ColorPlan
