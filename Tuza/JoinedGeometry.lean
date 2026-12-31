import Tuza.JoinedTargets

/-! # Coordinates for the two adjacent priority singles -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}

theorem PriorityJoin.shape (J : C.PriorityJoin S T f g t) (hf : IsFeasible (triangles G) F) :
    ∃ u v w x y, S = tri u v x ∧ T = tri u w y ∧ f = s(u,v) ∧ g = s(u,w) ∧
      t = s(v,w) ∧ [u,v,w,x,y].Nodup := by
  obtain ⟨u,v,w,rfl,rfl,rfl,hw⟩ := named_contact J.contact rfl
  obtain ⟨l,m,n,_,_,_,hs⟩ := (mem_triangles G).mp ((hf.valid _ J.left).subset (mem_singleton_self _))
  obtain ⟨x,hx⟩ := page_form (show s(u,v) ∈ tri l m n from hs ▸ J.first)
  obtain ⟨l',m',n',_,_,_,ht⟩ := (mem_triangles G).mp ((hf.valid _ J.right).subset (mem_singleton_self _))
  obtain ⟨y,hy⟩ := page_form (show s(u,w) ∈ tri l' m' n' from ht ▸ J.second)
  have hs' := hs.trans hx
  have ht' := ht.trans hy
  clear hs ht
  subst S T
  refine ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,?_⟩
  have h₁ := tri_distinct ((hf.valid _ J.left).subset (mem_singleton_self _))
  have h₂ := tri_distinct ((hf.valid _ J.right).subset (mem_singleton_self _))
  have h₃ := J.separate hf
  simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,
    Sym2.eq_iff] at h₃
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  grind only

def OffPriority (u v x : V) (e : Sym2 V) := e = s(u,x) ∨ e = s(v,x)

theorem SideContact.side (A : C.SideContact (tri u v x) s(u,v) e a r) :
    OffPriority u v x e := by
  have he := A.edge
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
  exact he.resolve_left A.other

theorem SideContact.out (A : C.SideContact S f e a r) (hf : IsFeasible (triangles G) F)
    (ht : {T} ∈ F) : a ∉ T ∧ r ∉ T := by
  exact ⟨fun hh => A.miss hf ht hh rfl,fun hh =>
    C.red_out hf A.red (IsFeasible.single_sub (C.single_ordinary ht) hh)⟩

theorem SideContact.avoid_outer (A : C.SideContact S f e a r) (hr : t ∉ extended G F) : a ≠ t :=
  ne_of_mem_of_not_mem (mem_union_left _ (in_old_support A.occupied)) hr

theorem SideBase.no_spoke (A : C.SideBase S f e a d r) (B : C.OrdinarySpoke b) : a ≠ b :=
  ne_of_mem_of_not_mem A.call.base_core B.off_ordinary_core

theorem Giant.side_on (A : C.Giant S f e m a r i) (B : C.SideBase S f k b d s)
    (hne : s ≠ r) : k = e := by
  have he := B.edge
  rw [A.face,mem_insert,mem_insert,mem_singleton] at he
  rcases he.resolve_left B.other with he|rfl
  · exact he
  obtain ⟨l,hl⟩ := C.tag_of_red B.red
  have heq := A.shares l ⟨b,d,s,B.call,hl,B.red,B.triangle⟩
  subst l
  rcases hl with ⟨_,hs⟩|⟨j,hj,heq,_⟩
  · exact (hne hs).elim
  · have hmem : r ∈ C.zone j := by rw [heq]; simp [zone,hj]
    exact (A.outer (zone_sub_extended (mem_filter.mp (C.sub hj)).1 hmem)).elim

end Tuza.ColorPlan

