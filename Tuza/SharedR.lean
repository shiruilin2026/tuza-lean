import Tuza.MultipleSmall

/-! # The shared contact R at a third-demand addition (Lemma 17.1)

The singles are uvx and uwy. The contact R uses uv, uw and the red vw.
The paired released bases are uz on ux and xw on vx.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure SharedR (C : ColorPlan G F) (u v x w y z : V) (d l : Sym2 V) : Prop where
  join : C.GuardLink u v x w y
  distinct : [u,v,w,x,y,z].Nodup
  third : C.SideBase (tri u v x) s(u,v) s(u,x) s(u,z) d s(x,z)
  short : C.SideBase (tri u v x) s(u,v) s(v,x) s(x,w) l s(v,w)
  outer : s(x,z) ∉ extended G F
  pair : C.Paired d l
  clear : ∀ k, ¬C.PlainKey s(u,x) k

namespace SharedR
variable (A : C.SharedR u v x w y z d l)
include A

theorem nodup : [u,v,w,x,y].Nodup := by
  have hd := A.distinct
  simp at hd ⊢
  grind only

theorem red_ne : s(x,z) ≠ s(v,w) := by
  have hd := A.distinct
  simp at hd
  rw [ne_eq,Sym2.eq_iff]
  grind only

theorem red_off (B : C.SideContact (tri u w y) s(u,w) k b s) : s ≠ s(x,z) := by
  obtain ⟨c,hc,hc'⟩ := common_vertex_in_triangle B.triangle (by simp : k ∈ _) (by simp : s ∈ _)
  have ht := endpoint_of_tri B.edge hc
  rintro rfl
  have hd := A.distinct
  simp at hd
  rw [Sym2.mem_iff] at hc'
  grind only

theorem short_off (B : C.SideContact (tri u w y) s(u,w) s(u,y) b s) : b ≠ s(x,w) := by
  obtain ⟨c,hc,hc'⟩ := common_vertex_in_triangle B.triangle
    (by simp : s(u,y) ∈ _) (by simp : b ∈ _)
  rintro rfl
  have hd := A.distinct
  simp at hd
  rw [Sym2.mem_iff] at hc hc'
  grind only

theorem base_off (B : C.SideContact (tri u w y) s(u,w) s(w,y) b s) : b ≠ s(u,z) := by
  obtain ⟨c,hc,hc'⟩ := common_vertex_in_triangle B.triangle
    (by simp : s(w,y) ∈ _) (by simp : b ∈ _)
  rintro rfl
  have hd := A.distinct
  simp at hd
  rw [Sym2.mem_iff] at hc hc'
  grind only

include h hinj
theorem indispensable :
    ¬ C.Dispensable (tri u w y) {s(u,v),s(u,w),s(v,w)} := by
  intro hd
  rw [← book_sides] at hd
  obtain ⟨a,p,r,b,q,s,B⟩ := GuardLink.certificate A.join h hinj hd
  have ha : a = s(u,z) := by
    by_contra hn
    exact B.no_avoiding h hinj A.join A.third A.outer A.red_ne (A.red_off B.first.contact)
      hn (A.red_off B.second.contact) (A.base_off B.second.contact)
  subst a
  obtain rfl := B.first.call.same_base A.third.call h.feasible
  obtain rfl := B.pair.unique h.feasible A.pair
  obtain rfl := B.second.call.same_input A.short.call h.feasible hinj
  have hred : s = s(y,x) := by
    obtain ⟨i,j,c,he,hb,hs,_⟩ := named_contact B.second.triangle rfl
    have hn := A.distinct
    rw [Sym2.eq_iff] at he hb
    simp at hn
    grind only
  subst s
  have h₁ : G.Adj u x := triangle_subset_edges G
    ((h.feasible.valid _ A.join.left).subset (mem_singleton_self _)) A.third.edge
  have h₂ : G.Adj u y := triangle_subset_edges G
    ((h.feasible.valid _ A.join.right).subset (mem_singleton_self _)) B.first.edge
  have h₃ : G.Adj y x := triangle_subset_edges G B.second.triangle (by simp : s(y,x) ∈ _)
  have ht := triangle_mem G h₁ h₃.symm h₂.symm
  rw [book_sides,eq_swap (a := x) (b := y)] at ht
  obtain ⟨k,hk⟩ := C.tag_of_red B.second.red
  exact A.clear k ⟨_,C.single_nonbase h.feasible A.join.right B.first.edge,
    _,hk,B.second.red,ht⟩

end SharedR
end Tuza.ColorPlan
