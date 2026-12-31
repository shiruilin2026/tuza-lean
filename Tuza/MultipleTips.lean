import Tuza.MultipleSpoke

/-! # Exterior tips at a multiple-addition demand (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

/-- A multiple-addition demand e beside the long demand f.
In the exceptional two-exterior row the joining red occurs
on e as a basic key. -/
structure MultipleHigh (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e t : Sym2 V) : Prop where
  edge : e ∈ S
  other : e ≠ f
  empty : ∀ k ∈ S, k ≠ f → k ≠ e → C.basicTriangles k = ∅
  many : Three (C.ExteriorOption e) ∨ (Two (C.ExteriorOption e) ∧ C.BasicKey e t)

theorem MultipleHigh.from_count (hs : {S} ∈ F) (he : e ∈ S) (hef : e ≠ f)
    (hempty : ∀ k ∈ S, k ≠ f → k ≠ e → C.basicTriangles k = ∅)
    (hc : 3 ≤ (C.exteriorBases e).card ∨ 2 ≤ (C.exteriorBases e).card ∧ C.BasicKey e t) :
    C.MultipleHigh S f e t := by
  refine ⟨he,hef,hempty,?_⟩
  rw [← card_exteriorOptions hs he] at hc
  rcases hc with hc|⟨hc,ht⟩
  · left
    obtain ⟨r,s,p,hr,hs,hp,h₁,h₂,h₃⟩ := two_lt_card_iff.mp hc
    exact ⟨r,s,p,mem_exteriorOptions.mp hr,mem_exteriorOptions.mp hs,
      mem_exteriorOptions.mp hp,h₁,h₂,h₃⟩
  obtain ⟨r,s,hr,hs,h₁⟩ := one_lt_card_iff.mp hc
  exact .inr ⟨⟨r,s,mem_exteriorOptions.mp hr,mem_exteriorOptions.mp hs,h₁⟩,ht⟩

namespace GuardLink
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)
include h J hn

theorem exterior_tip (A : C.SideBase (tri u v x) s(u,v) e a d r)
    (hr : r ∉ extended G F) (hrt : r ≠ s(v,w))
    (hempty : e = s(v,x) → C.basicTriangles s(u,x) = ∅)
    (he : e = s(α,β)) (ha : a = s(α,z)) (hr' : r = s(β,z)) :
    z ∉ [u,v,w,x,y] := by
  rcases A.contact.side with rfl|rfl
  · exact A.common_tip h J.left J.right he ha hr'
  have ho := A.contact.out h.feasible J.left
  have hp := A.contact.avoid_outer J.outer
  have hT := (h.feasible.valid _ J.right).subset (mem_singleton_self _)
  have hS := (h.feasible.valid _ J.left).subset (mem_singleton_self _)
  have hz : z ≠ y := by
    rintro rfl
    have hey : G.Adj β z := triangle_subset_edges G A.triangle (by simp [hr'] : s(β,z) ∈ _)
    have hor : s(β,z) ∉ extended G F := hr' ▸ hr
    rw [Sym2.eq_iff] at he
    rcases he with ⟨_,rfl⟩|⟨rfl,_⟩
    · have hux : G.Adj u x := triangle_subset_edges G hS (tip_edge u v x)
      have huz : G.Adj u z := triangle_subset_edges G hT (tip_edge u w z)
      have hm := C.mem_basicTriangles.mpr ⟨triangle_mem G hux hey huz.symm,
        _,C.single_nonbase h.feasible J.right (tip_edge u w z),_,hor,book_sides ..⟩
      rw [hempty rfl] at hm
      exact notMem_empty _ hm
    · have hwz : s(w,z) ∈ tri u w z := by simp [book_sides]
      have h₁ : G.Adj w z := triangle_subset_edges G hT hwz
      have h₂ : G.Adj v w := triangle_subset_edges G J.contact (by simp : s(v,w) ∈ _)
      have hw := triangle_mem G h₂ h₁ hey.symm
      rw [book_sides,pair_comm (s(v,z)),insert_comm] at hw
      exact C.no_two_loose h (C.single_nonbase h.feasible J.right hwz) hw
        (.inl ⟨J.outer,rfl⟩) (.inl ⟨hor,rfl⟩)
  have ht := A.triangle
  rw [he,ha,hr',← book_sides] at ht
  have h₁ := tri_distinct ht
  subst a r
  clear * - ho hp hrt hz h₁ hn he
  simp only [book_sides,mem_insert,mem_singleton,ne_eq,Sym2.eq_iff,List.mem_cons,List.not_mem_nil,
    List.nodup_cons,List.nodup_nil] at *
  grind only

end GuardLink

end Tuza.ColorPlan
