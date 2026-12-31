import Tuza.RegularBookBounds
import Tuza.Dominate

/-! # The six, five and reserved spoke bounds on the actual rows -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 Tuza.Credits.RegularPlan
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {x y z d u v : V} {i j : PageGroup (Sym2 V)} {r : X.rows}
    {e : Sym2 V} {T : Finset (Sym2 V)}

/-- One surviving row, oriented with its unused edge first. -/
structure Frame (X : C.RegularIndex) (r : X.rows) (x y z d : V) (i j : PageGroup (Sym2 V)) : Prop where
  site : X.single (X.owner r) = tri x y z
  edge : X.edge (X.owner r) = s(x,y)
  choice : X.choice r = tri x y d
  books : C.BookRows x y z d i j

theorem frame (X : C.RegularIndex) (h : IsOptimal (triangles G) F) (r : X.rows) :
    ∃ x y z d i j, X.Frame r x y z d i j := by
  have L := X.regular r
  have hs := (h.feasible.valid _ L.single).subset (mem_singleton_self _)
  obtain ⟨x,y,d,i,j,he,hc,A⟩ := L.choice
  have hm : s(x,y) ∈ X.single (X.owner r) := he ▸ L.unused
  obtain ⟨a,b,c,_,_,_,ht⟩ := (mem_triangles G).mp hs
  rw [ht] at hm
  obtain ⟨z,hz⟩ := page_form hm
  have hsite := ht.trans hz
  rw [hsite,he] at L
  exact ⟨x,y,z,d,i,j,hsite,he,hc,L.book_rows h A⟩

namespace Frame
variable (A : X.Frame r x y z d i j)
include A

theorem swap : X.Frame r y x z d j i :=
  ⟨A.site.trans (tri_swap _ _ _),A.edge.trans eq_swap,A.choice.trans (tri_swap _ _ _),A.books.swap⟩

theorem alternate (q : X.rows) (hq : X.owner q = X.owner r) :
    ∃ v p l, X.choice q = tri x y v ∧ C.OrdinaryChoice x y v p l := by
  have L := X.regular q
  rw [hq,A.edge] at L
  obtain ⟨a,b,v,p,l,he,hc,B⟩ := L.choice
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,hc,B⟩
  exact ⟨_,_,_,hc.trans (tri_swap _ _ _),B.swap⟩

theorem left_mem : s(x,d) ∈ (X.choice r).erase (X.edge (X.owner r)) := by
  rw [A.choice,A.edge,mem_erase]
  have hn := tri_distinct A.books.choice.triangle
  exact ⟨by rw [Ne,Sym2.eq_iff]; grind only,tip_edge _ _ _⟩

theorem right_mem : s(y,d) ∈ (X.choice r).erase (X.edge (X.owner r)) := A.swap.left_mem

theorem degree_add (h : IsOptimal (triangles G) F) (b : X.sites → Bool) :
    X.degree (X.owner r) s(x,z) b + X.degree (X.owner r) s(y,z) b =
      ((X.neighbors (X.owner r)).filter fun t => b t).card := by
  apply X.degree_add _ h (X.regular r)
  · have hn := tri_distinct A.books.choice.triangle
    rw [Ne,Sym2.eq_iff]
    grind only
  rw [A.site,A.edge,book_sides]

theorem ten (h : IsOptimal (triangles G) F) (B : C.SpokeAt x z u) :
    SpokeEstimate X.owner X.left X.right (X.owner r) (X.neighbors (X.owner r)) 10 := by
  refine X.reserve_spokes h r ?_ ?_
  · have hn : (X.capacities r).card ≤ 6 :=
      (card_le_card sdiff_subset).trans (X.pool_card r h.feasible)
    have hq : ((X.capacities r).card : ℚ) ≤ 6 := by exact_mod_cast hn
    linarith
  intro q hq f hf
  refine mem_sdiff.mpr ⟨X.mem_pool.mpr ?_,disjoint_left.mp (X.survives q) (mem_erase.mp hf).2⟩
  obtain ⟨v,p,l,hv,H⟩ := A.alternate q hq
  have hn := A.books.spoke_alternatives h B H
  rw [hv,hq,A.edge,mem_erase,book_sides,mem_insert,mem_insert,mem_singleton] at hf
  rcases hf.2.resolve_left hf.1 with rfl|rfl
  · refine ⟨_,A.left_mem,mem_conflictSet.mpr ?_⟩
    rcases hn.1 with rfl|hopp
    · exact .inl rfl
    exact .inr ⟨H.first_spoke,hopp⟩
  refine ⟨_,A.right_mem,mem_conflictSet.mpr ?_⟩
  rcases hn.2 with rfl|hopp
  · exact .inl rfl
  exact .inr ⟨H.second_spoke,hopp⟩

theorem eight (h : IsOptimal (triangles G) F) (B : T ∈ C.baseTriangles s(x,z)) :
    SpokeEstimate X.owner X.left X.right (X.owner r) (X.neighbors (X.owner r)) 8 := by
  refine X.reserve_spokes h r ?_ ?_
  · have hs := X.survives r
    rw [A.choice] at hs
    obtain ⟨f,hf,hsup⟩ := A.books.base_conflict h B hs
    have hm : f ∈ X.pool r := X.mem_pool.mpr ⟨_,A.right_mem,hf⟩
    have hlt : (X.capacities r).card < (X.pool r).card := card_lt_card
      ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hm)).2 hsup⟩
    have hn : (X.capacities r).card ≤ 5 := by have := X.pool_card r h.feasible; omega
    have hq : ((X.capacities r).card : ℚ) ≤ 5 := by exact_mod_cast hn
    linarith
  intro q hq
  obtain ⟨v,p,l,hv,H⟩ := A.alternate q hq
  rw [hv,A.books.base_unique_choice h B H,← A.choice,hq]
  exact X.local_sub r

end Frame
end
end Tuza.ColorPlan.RegularIndex
