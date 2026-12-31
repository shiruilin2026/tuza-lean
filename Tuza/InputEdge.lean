import Tuza.RepeatedData
import Tuza.RequestCost

/-! # Distinct inputs and their relation to the single (§3) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F O : GroupFamily (Sym2 V)} {S T : Finset (Sym2 V)}
    {e f d : Sym2 V} {g : PageGroup (Sym2 V)}

theorem common_vertex_in_triangle (ht : T ∈ triangles G) (he : e ∈ T) (hf : f ∈ T) :
    ∃ x ∈ e, x ∈ f := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  simp only [tri,mem_insert,mem_singleton] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
    first | (refine ⟨a,?_,?_⟩ <;> simp; done)
          | (refine ⟨b,?_,?_⟩ <;> simp; done)
          | (refine ⟨c,?_,?_⟩ <;> simp)

/-- An endpoint of the base is joined in the support to both endpoints
of the closing. -/
theorem ValidGroup.base_to_tip (h : ValidGroup (triangles G) g) (hc : g.card = 2)
    (hf : f ∈ fixedEdges g) (hd : d ∈ closings G g)
    {u v : V} (hu : u ∈ f) (hv : v ∈ d) : u ≠ v ∧ s(u,v) ∈ support g := by
  obtain ⟨a,b,x,y,rfl,hne,hint⟩ := h.shape hc
  obtain rfl := mem_singleton.mp (closing_subset G a b x y hd)
  rw [fixed_pair,hint,mem_singleton] at hf
  subst f
  obtain ⟨_,hbx,hxa⟩ := tri_distinct (h.subset (by simp : tri a b x ∈ _))
  obtain ⟨_,hby,hya⟩ := tri_distinct (h.subset (by simp : tri a b y ∈ _))
  simp only [Sym2.mem_iff] at hu hv
  simp only [support_pair,mem_union,tri,mem_insert,mem_singleton,Sym2.eq_iff]
  grind only

theorem IsFeasible.input_off_single (h : IsFeasible (triangles G) F)
    (hs : {S} ∈ F) (hg : g ∈ books F) (hf : f ∈ fixedEdges g)
    (hd : d ∈ closings G g) (he : e ∈ S) (ht : T ∈ triangles G)
    (het : e ∈ T) (hft : f ∈ T) {v : V} (hv : v ∈ d) :
    ¬ OnGroup {S} v := by
  obtain ⟨hg,hc⟩ := mem_filter.mp hg
  obtain ⟨u,hu,huf⟩ := common_vertex_in_triangle ht het hft
  obtain ⟨hn,hmem⟩ := (h.valid _ hg).base_to_tip hc hf hd huf hv
  rintro ⟨q,hq,hvq⟩
  rw [support_singleton] at hq
  have hne : g ≠ {S} := by rintro rfl; simp at hc
  apply disjoint_left.mp (h.disjoint hg hs hne) hmem
  rw [support_singleton]
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp ((h.valid _ hs).subset (mem_singleton_self S))
  exact edge_of_endpoints (endpoint_of_tri he hu) (endpoint_of_tri hq hvq) hn

namespace ColorPlan
/-- Each source representing an input is unique among the released sources. -/
def DistinctInputs (C : ColorPlan G F) : Prop :=
  (C.release : Set (PageGroup (Sym2 V))).PairwiseDisjoint (closings G)

theorem distinct_of_sources (C : ColorPlan G F) (h : IsFeasible (triangles G) F)
    (X : Sources G O) (hr : C.release = (supplement G O).image X.source) :
    C.DistinctInputs := by
  intro i hi j hj hne
  have hx (g) (hg : g ∈ C.release) {d} (he : d ∈ closings G g) : X.source d = g := by
    obtain ⟨hg',hc⟩ := mem_filter.mp (C.ordinary hg)
    have hv := h.valid g (mem_sdiff.mp hg').1
    rw [hr] at hg
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    exact congrArg X.source (card_le_one.mp (hv.closings_card hc) _ he _ (X.closing _ ha).2)
  exact disjoint_left.mpr fun a hai haj => hne ((hx i hi hai).symm.trans (hx j hj haj))

end ColorPlan
end Tuza
