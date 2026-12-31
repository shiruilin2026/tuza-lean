import Tuza.ListBridge
import Tuza.FanTips

/-! # External witnesses for simultaneous exchanges

After freeing their class edges, ordinary nonbase witnesses with tips
outside the removed singles have partners among the retained groups.
Only the choice of the exposed edges depends on the reorientation.
-/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {a b c x y z u v : V} {X : Finset V} {e f g r k : Sym2 V}
    {T U : Finset (Sym2 V)}

def Within (D : GroupFamily (Sym2 V)) (X : Finset V) : Prop :=
  ∀ e ∈ occupied D, ∀ x ∈ e, x ∈ X

/-- One external witness, ready to attach at its partner. -/
structure AtDemand (G : SimpleGraph V) (H D : GroupFamily (Sym2 V))
    (a b u : V) : Prop where
  triangle : tri a b u ∈ triangles G
  partner : HasPartner (H \ D) (tri a b u)
  only : ∀ x ∈ tri a b u, x ∈ occupied D → x = s(a,b)

theorem IsFeasible.external_partner (h : IsFeasible (triangles G) H)
    (hD : D ⊆ H) (he : e ∈ occupied D)
    (hf : f ∈ occupied H) (hfn : f ∉ bases H)
    (hfd : f ∉ occupied D) (hr : r ∉ occupied H) :
    HasPartner (H \ D) {e,f,r} := by
  obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hf
  have hi' : i ∈ H \ D := mem_sdiff.mpr ⟨hi,fun hd =>
    hfd (support_subset_occupied hd hfi)⟩
  have one {j} (hj : j ∈ H \ D) {q} (hq : q ∈ ({e,f,r} : Finset _))
      (hm : q ∈ support j) : q = f := by
    rcases mem_insert.mp hq with rfl | hq
    · exact False.elim (disjoint_left.mp (h.disjoint_parts hD) he
        (support_subset_occupied hj hm))
    rcases mem_insert.mp hq with rfl|hq
    · rfl
    rw [mem_singleton.mp hq] at hm
    exact False.elim (hr (support_subset_occupied (mem_sdiff.mp hj).1 hm))
  refine ⟨i,hi',⟨?_,?_⟩,?_⟩
  · have h₁ : {e,f,r} ∩ support i = ({f} : Finset _) := by
      ext q
      rw [mem_inter,mem_singleton]
      exact ⟨fun hq => one hi' hq.1 hq.2,by rintro rfl; exact ⟨by simp,hfi⟩⟩
    rw [h₁,card_singleton]
  · intro hc
    have hn : ¬∀ t ∈ i, f ∈ t := fun hh => hfn
      (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hi,hc⟩,mem_fixed_iff.mpr ⟨hfi,hh⟩⟩)
    push Not at hn
    obtain ⟨t,ht,hft⟩ := hn
    exact ⟨t,ht,disjoint_left.mpr fun _ hq hm =>
      hft ((one hi' hq (subset_support ht hm)) ▸ hm)⟩
  · intro j hj hn
    refine disjoint_left.mpr fun _ hq hm => hn (h.owner (mem_sdiff.mp hj).1 hi ?_ hfi)
    exact (one hj hq hm) ▸ hm

namespace ColorPlan

/-- A witness may use a block input on its tagged edge. -/
structure OpenTip (C : ColorPlan G F) (a b u : V) (r : Sym2 V) : Prop where
  triangle : tri a b u ∈ triangles G
  classed : ∃ k, C.Tag r k
  edge : ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), tri a b u = {s(a,b),f,r}

theorem BasicTipKey.openTip (ha : C.BasicTipKey a b u k) : C.OpenTip a b u k :=
  ⟨ha.1,⟨k,.inl ⟨ha.2.1,rfl⟩⟩,ha.2.2⟩

theorem OpenTip.swap (w : C.OpenTip a b u r) : C.OpenTip b a u r := by
  obtain ⟨ht,hr,f,hf,he⟩ := w
  exact ⟨by rwa [tri_swap],hr,f,hf,by rw [tri_swap,Sym2.eq_swap (a := b) (b := a),he]⟩

theorem OpenTip.ends (w : C.OpenTip a b u r) {f} (he : tri a b u = {s(a,b),f,r}) :
    u ∈ f ∧ u ∈ r := by
  obtain ⟨hab,hbu,hua⟩ := tri_distinct w.triangle
  have hx : s(a,u) ∈ ({s(a,b),f,r} : Finset _) := he ▸ tip_edge _ _ _
  have hy : s(b,u) ∈ ({s(a,b),f,r} : Finset _) := by rw [← he]; simp [tri]
  have hn : s(a,u) ≠ s(b,u) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have ha : s(a,u) ≠ s(a,b) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hb : s(b,u) ≠ s(a,b) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hv : u ∈ s(a,u) := by simp
  have hv' : u ∈ s(b,u) := by simp
  simp only [mem_insert,mem_singleton] at hx hy
  grind only

theorem OpenTip.ready (w : C.OpenTip a b u r)
    (h : IsFeasible (triangles G) H) (ho : F \ C.B ⊆ H) (hd : D ⊆ H)
    (hw : Within D X) (hu : u ∉ X) (he : s(a,b) ∈ occupied D)
    (hr : r ∉ occupied H) : AtDemand G H D a b u := by
  obtain ⟨f,hf,heq⟩ := w.edge
  have hfd : f ∉ occupied D := fun hm => hu (hw f hm u (w.ends heq).1)
  obtain ⟨hf,hfn⟩ := mem_sdiff.mp hf
  have hn : f ∉ bases H := by
    intro hfm
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hf
    obtain ⟨j,hj,hfj⟩ := mem_biUnion.mp hfm
    obtain ⟨hj,hjc⟩ := mem_filter.mp hj
    obtain rfl := h.owner (ho hi) hj hfi (fixed_subset _ hfj)
    exact hfn (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hi,hjc⟩,hfj⟩)
  refine ⟨w.triangle,?_,?_⟩
  · rw [heq]
    exact h.external_partner hd he (occupied_mono ho hf) hn hfd hr
  · intro x hx hm
    rw [heq,mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with hx | rfl | rfl
    · exact hx
    · exact False.elim (hfd hm)
    · exact False.elim (hr (occupied_mono hd hm))

theorem HasBasicTip.ready (w : C.HasBasicTip a b u)
    (h : IsFeasible (triangles G) F) (hd : D ⊆ F)
    (hw : Within D X) (hu : u ∉ X) (he : s(a,b) ∈ occupied D) :
    AtDemand G F D a b u := by
  obtain ⟨k,hk⟩ := w
  exact hk.openTip.ready h sdiff_subset hd hw hu he
    (fun hm => hk.2.1 (mem_union_left _ hm))

end ColorPlan
end Tuza
