import Tuza.BookRows

/-! # Opposite ordinary spokes on one vertex (§8.1) -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {x y z d u v t : V} {i j : PageGroup (Sym2 V)}

/-- Two different spokes through one vertex, on opposite pages of a book,
identify its two tips and a base endpoint. -/
theorem ValidGroup.opposed_tips (hv : ValidGroup (triangles G) i) (hc : i.card = 2)
    (hd : s(x, d) ∉ fixedEdges i) (ht : s(x, t) ∉ fixedEdges i)
    (hall : ∀ p ∈ i, s(x, d) ∈ p ∨ s(x, t) ∈ p) :
    ∃ u, i = {tri x u d,tri x u t} := by
  obtain ⟨a,b,c,r,rfl,hcr,hb⟩ := hv.shape hc
  have h₁ := hall (tri a b c) (by simp)
  have h₂ := hall (tri a b r) (by simp)
  have ha : x = a ∨ x = b ∨ x = c := h₁.elim
    (fun he => endpoint_of_tri he (by simp : x ∈ s(x, d)))
    (fun he => endpoint_of_tri he (by simp : x ∈ s(x, t)))
  have hr : x = a ∨ x = b ∨ x = r := h₂.elim
    (fun he => endpoint_of_tri he (by simp : x ∈ s(x, d)))
    (fun he => endpoint_of_tri he (by simp : x ∈ s(x, t)))
  obtain ⟨_,hbc,hca⟩ := tri_distinct (hv.subset (by simp : tri a b c ∈ _))
  obtain ⟨_,hbr,hra⟩ := tri_distinct (hv.subset (by simp : tri a b r ∈ _))
  have hxc : x ≠ c := by grind only
  have hxr : x ≠ r := by grind only
  rw [fixed_pair,hb,mem_singleton] at hd ht
  simp only [book_sides,mem_insert,mem_singleton,hd,ht,false_or] at h₁ h₂
  simp only [Sym2.eq_iff,hxc,hxr,false_and,or_false] at h₁ h₂
  have hx : (x = a ∨ x = b) ∧ ((d = c ∧ t = r) ∨ (d = r ∧ t = c)) := by grind only
  rcases hx with ⟨rfl|rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨b,rfl⟩
  · exact ⟨b,pair_comm _ _⟩
  · exact ⟨a,by rw [tri_swap a x d,tri_swap a x t]⟩
  · exact ⟨a,by rw [tri_swap a x d,tri_swap a x t,pair_comm]⟩

/-- A spoke through one base endpoint has a companion spoke through
the other endpoint, with the same tip. -/
theorem IsFeasible.companion_spoke (h : IsFeasible (triangles G) F)
    (hi : i ∈ books F) (hb : s(x, u) ∈ fixedEdges i)
    (ht : s(x, t) ∈ support i) (hn : s(x, t) ∉ core F) :
    s(u, t) ∈ support i ∧ s(u, t) ∉ core F := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  have hv := h.valid _ hi
  have hc' := hv.fixed_card (triangles_triple G)
  rw [ite_eq_left hc] at hc'
  have hut : u ≠ t := fun heq => hn (mem_biUnion.mpr ⟨i,hi,heq ▸ hb⟩)
  obtain ⟨p,hp,htp⟩ := mem_biUnion.mp ht
  have hbp := (mem_fixed_iff.mp hb).2 p hp
  have htp' := triangle_ends (hv.subset hp) hbp htp (by simp : u ∈ s(x, u))
    (by simp : t ∈ s(x, t)) hut
  have hs := subset_support hp htp'
  refine ⟨hs,?_⟩
  intro hc
  obtain ⟨k,hk,hutk⟩ := mem_biUnion.mp hc
  have heq := h.owner hi hk hs (fixed_subset _ hutk)
  subst k
  have he := card_le_one.mp (by omega : (fixedEdges i).card ≤ 1) _ hb _ hutk
  have hxt := (show G.Adj x t from triangle_subset_edges G (hv.subset hp) htp).ne
  rw [Sym2.eq_iff] at he
  grind only

namespace ColorPlan.BookRows
variable {C : ColorPlan G F} (L : C.BookRows x y z d i j) (h : IsOptimal (triangles G) F)
include L h

theorem opposed_book (A : C.SpokeAt x z t) (hne : t ≠ d) :
    ∃ u, i = {tri x u d,tri x u t} := by
  obtain ⟨k,hk,hdk,_,hall⟩ := (L.location h A).2.resolve_left hne
  obtain ⟨hi,hc⟩ := mem_filter.mp L.choice.left
  have ho : IsFeasible (triangles G) (F \ C.B) := h.feasible.mono sdiff_subset
  obtain rfl := ho.owner hi hk L.choice.first hdk
  obtain ⟨_,_,_,hn⟩ := A.spoke
  exact (ho.valid _ hi).opposed_tips hc (fun hm => L.choice.first_spoke
    (mem_biUnion.mpr ⟨_,hi,hm⟩)) (fun hm => hn (mem_biUnion.mpr ⟨_,hi,hm⟩)) hall

theorem at_fixed_endpoint (A : C.SpokeAt x z t) (hb : s(d, u) ∈ fixedEdges i) : t = d := by
  by_contra hne
  obtain ⟨a,rfl⟩ := L.opposed_book h A hne
  have hi := (mem_filter.mp L.choice.left).1
  obtain ⟨_,had,hdx⟩ := tri_distinct ((h.feasible.valid _ (mem_sdiff.mp hi).1).subset
    (by simp : tri x a d ∈ _))
  have hdt := (mem_fixed_iff.mp hb).2 (tri x a t) (by simp)
  have hd := endpoint_of_tri hdt (by simp : d ∈ s(d, u))
  grind only

theorem two_tips (A : C.SpokeAt x z u) (B : C.SpokeAt x z v) (hne : u ≠ v) :
    ∃ w, i = {tri x w u,tri x w v} := by
  by_cases hu : u = d
  · subst u
    exact L.opposed_book h B hne.symm
  have hv : v = d := by_contra fun hv => hne (L.other_unique h A B hu hv)
  subst v
  obtain ⟨w,hw⟩ := L.opposed_book h A hu
  exact ⟨w,hw.trans (pair_comm _ _)⟩

theorem unique_choice (A : C.SpokeAt x z t) (hn : ¬ C.SpokeAt y z t)
    {v : V} {p q : PageGroup (Sym2 V)} (R : C.OrdinaryChoice x y v p q) : v = d := by
  have L' := L.at_choice R
  have hd : t ≠ d := by rintro rfl; exact hn (L.also_right h A)
  have hv : t ≠ v := by rintro rfl; exact hn (L'.also_right h A)
  obtain ⟨_,_,_,ht⟩ := A.spoke
  exact (h.feasible.mono sdiff_subset).opposed_unique
    ((L'.location h A).2.resolve_left hv).symm ((L.location h A).2.resolve_left hd).symm
    ht R.first_spoke L.choice.first_spoke (tri_distinct R.triangle).2.2.symm
    (tri_distinct L.choice.triangle).2.2.symm

end ColorPlan.BookRows
end Tuza
