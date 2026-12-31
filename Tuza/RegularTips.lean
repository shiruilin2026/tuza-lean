import Tuza.RegularRows

/-! # Tips of a neighboring regular choice

In a common contact through yz the tip x of a choice on the other
single would create a contact on the unused xy, or a second book
contact at xz. The other endpoint d of the basic spoke xd has a
single exceptional possibility.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v d t b : V} {i j p : PageGroup (Sym2 V)}
    {S T R : Finset (Sym2 V)} {m r w k e f : Sym2 V}

theorem OrdinarySpoke.adj (A : C.OrdinarySpoke s(x,y)) (h : IsFeasible (triangles G) F) :
    G.Adj x y := by
  obtain ⟨_,hi,he,_⟩ := A
  exact h.support_edge (mem_sdiff.mp (mem_filter.mp hi).1).1 he

theorem OrdinarySpoke.rev (A : C.OrdinarySpoke s(x,y)) : C.OrdinarySpoke s(y,x) :=
  eq_swap ▸ A

theorem OrdinarySpoke.off_single (A : C.OrdinarySpoke e) (hs : {T} ∈ F) : e ∉ T := by
  obtain ⟨_,_,_,hn⟩ := A
  exact fun he => hn (mem_biUnion.mpr ⟨_,C.single_ordinary hs,by simpa using he⟩)

theorem OrdinarySpoke.not_red (A : C.OrdinarySpoke e) (h : IsFeasible (triangles G) F) :
    ¬ C.Red e := fun hr => C.red_out h hr (mem_sdiff.mp A.nonbase).1

theorem OrdinarySpoke.no_red_pair (A : C.OrdinarySpoke s(x,d))
    (h : IsOptimal (triangles G) F) (B : C.OrdinarySpoke s(y,d))
    (he : G.Adj x y) (hr : C.Red s(x,y)) : False := by
  have ht := triangle_mem G he (B.adj h.feasible) (A.adj h.feasible).symm
  have ht' : tri x y d = {s(x,d),s(y,d),s(x,y)} := by
    rw [book_sides]
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  obtain ⟨i,hi,hA,_⟩ := id A
  obtain ⟨j,hj,hB,_⟩ := id B
  by_cases hij : i = j
  · subst j
    have hc := C.red_inter h.feasible ht (by simp [tri] : s(x,y) ∈ _) hr (mem_filter.mp hi).1
    have heq := card_le_one.mp hc _ (mem_inter.mpr ⟨tip_edge _ _ _,hA⟩)
      _ (mem_inter.mpr ⟨by simp [tri],hB⟩)
    rw [Sym2.eq_iff] at heq
    exact he.ne (by grind only)
  exact C.no_two_books h ht ht' (C.red_out h.feasible hr) (C.nonbase_blue A.nonbase)
    (C.nonbase_blue B.nonbase) hi hj hij hA hB

theorem OrdinarySpoke.no_loose_pair (A : C.OrdinarySpoke s(x,d))
    (h : IsOptimal (triangles G) F) (hy : G.Adj x y) (hd : G.Adj d y)
    (hr : C.Red s(x,y)) (hr' : C.Red s(d,y)) : False := by
  obtain ⟨_,h₁⟩ := C.tag_of_red hr
  obtain ⟨_,h₂⟩ := C.tag_of_red hr'
  refine C.no_two_loose h A.nonbase ?_ h₁ h₂
  rw [← book_sides]
  exact triangle_mem G (A.adj h.feasible) hd hy.symm

namespace Regular
variable (L : C.Regular T m R)
include L

/-- Which endpoint is the tip, and which is on the unused edge? -/
theorem spoke_ends (hf : s(x,t) ∈ R.erase m) :
    (x ∈ m ∧ ∀ v ∈ m, C.OrdinarySpoke s(t,v)) ∨
    (t ∈ m ∧ ∀ v ∈ m, C.OrdinarySpoke s(x,v)) := by
  obtain ⟨a,b,d,i,j,rfl,rfl,B⟩ := L.choice
  have hall (v) (hv : v ∈ s(a,b)) : C.OrdinarySpoke s(d,v) := by
    rw [eq_swap]
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact ⟨_,B.left,B.first,B.first_spoke⟩
    exact ⟨_,B.right,B.second,B.second_spoke⟩
  rw [mem_erase,book_sides,mem_insert,mem_insert,mem_singleton] at hf
  rcases hf.2.resolve_left hf.1 with hf|hf <;>
    rcases Sym2.eq_iff.mp hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨by simp,hall⟩
  · exact .inr ⟨by simp,hall⟩
  · exact .inl ⟨by simp,hall⟩
  exact .inr ⟨by simp,hall⟩

theorem no_contact (h : IsFeasible (triangles G) F) (hm : m = s(x,y))
    (hf : s(x,d) ∈ Tuza.occupied (F \ C.B) \ bases (F \ C.B))
    (hx : G.Adj x d) (hy : G.Adj y d) (hr : C.Red s(y,d)) : False := by
  obtain ⟨_,hk⟩ := C.tag_of_red hr
  have ht := (h.valid _ L.single).subset (mem_singleton_self _)
  have hxy : G.Adj x y := triangle_subset_edges G ht (hm ▸ L.unused : s(x,y) ∈ T)
  refine L.clear _ ⟨_,hf,_,hk,?_⟩
  rw [hm,← book_sides]
  exact triangle_mem G hxy hy hx.symm

end Regular

theorem CommonContact.split (A : C.CommonContact S T s(y,z) w r) :
    ∃ v, (w = s(y,v) ∧ r = s(z,v)) ∨ (w = s(z,v) ∧ r = s(y,v)) := by
  obtain ⟨a,b,v,he,hf,hr,_⟩ := named_contact A.triad rfl
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨v,.inl ⟨hf,hr⟩⟩
  exact ⟨v,.inr ⟨hf,hr⟩⟩

theorem Regular.endpoint (L : C.Regular T m R) (h : IsFeasible (triangles G) F)
    (hw : s(y,v) ∈ T) : y ∈ m ∨ v ∈ m := by
  obtain ⟨a,ha,hm⟩ := common_vertex_in_triangle
    ((h.valid _ L.single).subset (mem_singleton_self _)) hw L.unused
  rcases Sym2.mem_iff.mp ha with rfl|rfl
  · exact .inl hm
  exact .inr hm

theorem CommonContact.no_x_tip (A : C.CommonContact (tri x y z) T s(y,z) w r)
    (h : IsOptimal (triangles G) F) (L : C.BookRows x y z d i j)
    (B : C.SpokeAt x z u) (he : s(z,u) ∉ extended G F)
    (M : C.Regular T m R) (hn : s(y,u) ∉ T) (hx : ∀ v ∈ m, C.OrdinarySpoke s(x,v)) :
    False := by
  have hs := (h.feasible.valid _ A.first).subset (mem_singleton_self _)
  have hxy : y ∉ m := fun hy => (hx y hy).off_single A.first (by simp [tri])
  have hxz : z ∉ m := fun hz => (hx z hz).off_single A.first (tip_edge _ _ _)
  obtain ⟨v,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.split
  · have hv := hx v ((M.endpoint h.feasible A.right).resolve_left hxy)
    have h₁ : G.Adj x z := triangle_subset_edges G hs (tip_edge _ _ _)
    have h₂ : G.Adj z v := triangle_subset_edges G A.triad (by simp : s(z,v) ∈ _)
    have D : C.SpokeAt x z v :=
      ⟨triangle_mem G h₁ h₂ (hv.adj h.feasible).symm,hv,A.red⟩
    have heq := (L.basic_row h B he _).mp (.inr D.contact)
    obtain rfl := tri_tip_inj D.triangle heq
    exact hn A.right
  have hv := hx v ((M.endpoint h.feasible A.right).resolve_left hxz)
  have h₁ : G.Adj x y := triangle_subset_edges G hs (by simp [tri] : s(x,y) ∈ _)
  have h₂ : G.Adj y v := triangle_subset_edges G A.triad (by simp : s(y,v) ∈ _)
  obtain ⟨k,hk⟩ := C.tag_of_red A.red
  refine L.clear k ⟨_,hv.nonbase,_,hk,?_⟩
  rw [← book_sides]
  exact triangle_mem G h₁ h₂ (hv.adj h.feasible).symm

theorem CommonContact.d_tip (A : C.CommonContact (tri x y z) T s(y,z) w r)
    (h : IsOptimal (triangles G) F) (B : C.SpokeAt y z d) (he : s(z,d) ∉ extended G F)
    (M : C.Regular T m R) (hd : ∀ v ∈ m, C.OrdinarySpoke s(d,v)) : y ∈ m := by
  have hzd : G.Adj z d := triangle_subset_edges G B.triangle (by simp [tri] : s(z,d) ∈ _)
  have hz : z ∉ m := fun hz => (hd z hz).rev.not_red h.feasible (.inl he)
  by_contra hy
  obtain ⟨v,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := A.split
  · have hv := hd v ((M.endpoint h.feasible A.right).resolve_left hy)
    have hvz : G.Adj v z :=
      (show G.Adj z v from triangle_subset_edges G A.triad (by simp : s(z,v) ∈ _)).symm
    exact hv.rev.no_loose_pair h hvz hzd.symm (by rw [eq_swap]; exact A.red)
      (by rw [eq_swap]; exact .inl he)
  have hv := hd v ((M.endpoint h.feasible A.right).resolve_left hz)
  have hyv : G.Adj y v := triangle_subset_edges G A.triad (by simp : s(y,v) ∈ _)
  exact B.spoke.no_red_pair h hv.rev hyv A.red

end Tuza.ColorPlan
