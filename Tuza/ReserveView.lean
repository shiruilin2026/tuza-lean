import Tuza.ReserveKit

/-! # The three remaining block vertices and the fresh base tip (§9) -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {i j : C.B}
    {e f r s : Sym2 V} {a b u v w t : V} {S : Finset V}
    (K : C.BlockKit) (h : IsFeasible (triangles G) F)

structure OneExterior (C : ColorPlan G F) (a b u : V) : Prop where
  triangle : tri a b u ∈ triangles G
  demand : s(a,b) ∈ C.blue
  partner : s(b,u) ∈ C.blue
  exterior : s(a,u) ∉ extended G F

structure ReserveView (K : C.BlockKit) (a b u t : V) (S : Finset V) : Prop where
  size : S.card ≤ 3
  left : a ∉ S
  right : b ∉ S
  tip : u ∉ S
  center : t = a ∨ t = b
  classify : ∀ r, C.MarkAt s(a,b) r →
    (∀ c, Cut.few S t c → Cut.same c r = true → ∀ σ, r ∈ K.buy false σ c) ∨
    (C.MarkBase s(a,b) r ∧ ∃ w v, (w = a ∨ w = b) ∧ v ≠ a ∧ v ≠ b ∧
       v ≠ u ∧ v ∉ S ∧ r = s(w,v))

namespace OneExterior
variable (A : C.OneExterior a b u)
include A

theorem fresh (H : C.MarkAt s(a,b) r) (H' : s(a,v) ∈ C.blue ∨ s(a,v) = r) :
    v ≠ u := by
  intro hv
  subst v
  apply A.exterior
  rcases H' with hb|rfl
  · exact mem_union_left _ (occupied_mono sdiff_subset (mem_sdiff.mp hb).1)
  obtain ⟨i,hi,hr⟩ := C.inBlock _ H.1
  exact C.block_subset_extended hi hr

include h
theorem view_empty (hn : ¬ ∃ i, C.FreeReserve s(a,b) i) :
    C.ReserveView K a b u a ∅ := by
  refine ⟨by simp,by simp,by simp,by simp,.inl rfl,?_⟩
  intro r H
  obtain ⟨i,hi⟩ := H.block
  by_cases hm : blockInputs G (F \ C.B) i.val = ∅
  · obtain ⟨w,v,hw,va,vb,eq,ha,_⟩ := H.shape
    exact .inr ⟨(H.dichotomy hi hm).resolve_right (fun h => hn ⟨i,h⟩),
      w,v,hw,va,vb,A.fresh H ha,notMem_empty _,eq⟩
  exact .inl (fun _ _ hc σ => K.paid_input h σ hi hc hm)

theorem view_at (L : C.FewMarks s(a,b)) (hi : C.FreeReserve s(a,b) i)
    (ht : t ∈ (K.block i).points) (ht' : t = a ∨ t = b) :
    C.ReserveView K a b u t ((K.block i).points.erase t) := by
  obtain ⟨hab,hbu,hua⟩ := tri_distinct A.triangle
  have uniq {x : V} (hv : x = a ∨ x = b) (hx : x ∈ (K.block i).points) : x = t := by
    have H := BlockKit.blue_out h i A.demand
    rw [K.on_block h i] at H
    grind only
  have hup : u ∉ (K.block i).points := by
    intro hu
    rcases ht' with rfl|rfl
    · have hz := (K.on_block h i).mpr ⟨ht,hu,hua.symm⟩
      rw [zone,ite_eq_left i.property] at hz
      exact A.exterior (C.block_subset_extended i.property hz)
    exact BlockKit.blue_out h i A.partner ((K.on_block h i).mpr ⟨ht,hu,hbu⟩)
  refine ⟨by rw [card_erase_of_mem ht,(K.complete h i).four],
    fun h => (mem_erase.mp h).1 (uniq (.inl rfl) (mem_erase.mp h).2),
    fun h => (mem_erase.mp h).1 (uniq (.inr rfl) (mem_erase.mp h).2),
    fun h => hup (mem_erase.mp h).2,ht',?_⟩
  intro r H
  obtain ⟨w,v,hw,va,vb,rfl,h₁,h₂⟩ := H.shape
  obtain ⟨j,hj⟩ := H.block
  by_cases hm : blockInputs G (F \ C.B) j.val = ∅
  case neg => exact .inl (fun _ _ hc σ => K.paid_input h σ hj hc hm)
  by_cases he : j = i
  · subst j
    have hwi := uniq hw ((K.on_block h i).mp hj).1
    subst w
    left
    intro c hf hc σ
    refine mem_biUnion.mpr ⟨i,mem_univ _,(K.complete h i).few_paid hf ?_ ?_ _⟩
    · rwa [K.edges]
    exact (show c t = c v by simpa using hc).symm
  right
  refine ⟨(H.dichotomy hj hm).resolve_right (fun hh => he (L.reserves _ _ hh hi)),
    w,v,hw,va,vb,A.fresh H h₁,?_,rfl⟩
  intro hh
  have htv : s(t,v) ∈ C.zone i.val := (K.on_block h i).mpr
    ⟨ht,(mem_erase.mp hh).2,(mem_erase.mp hh).1.symm⟩
  have hp : s(t,v) ∈ C.blue ∨ s(t,v) = s(w,v) := ht'.elim
    (fun e => e.symm ▸ h₁) (fun e => e.symm ▸ h₂)
  rcases hp with hb|eq
  · exact BlockKit.blue_out h i hb htv
  rw [eq] at htv
  exact he (Subtype.ext (C.zone_owner h (mem_filter.mp (C.sub j.property)).1
    (mem_filter.mp (C.sub i.property)).1 hj htv))

theorem view (L : C.FewMarks s(a,b)) : ∃ t S, C.ReserveView K a b u t S := by
  by_cases hh : ∃ i, C.FreeReserve s(a,b) i
  case neg => exact ⟨_,_,A.view_empty K h hh⟩
  obtain ⟨i,hi⟩ := hh
  obtain ⟨_,f,hf,r,hr,hred,ht⟩ := hi.1
  have hm : r ∈ C.marks := hred.resolve_left (fun hu => hu <|
    C.block_subset_extended i.property (by simpa [zone,i.property] using hr))
  have H : C.MarkAt s(a,b) r := ⟨hm,f,C.nonbase_blue hf,ht⟩
  obtain ⟨w,v,hw,_,_,rfl,_⟩ := H.shape
  exact ⟨_,_,A.view_at K h L hi ((K.on_block h i).mp hr).1 hw⟩

end OneExterior
end
end Tuza.ColorPlan
