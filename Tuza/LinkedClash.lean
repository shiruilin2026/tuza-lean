import Tuza.LinkedBase

/-! # Which opposite contacts can intersect the linked pair? (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace LinkedBase
variable (A : C.LinkedBase S f e a d p l r) (J : C.PriorityJoin S T f g t)
include A J h

theorem join_shared (B : C.SideContact T g k b r)
    (H : C.ExteriorOption e t) : False := by
  obtain ⟨u,v,x,rfl,rfl,rfl⟩ := triangle_common_order
    ((h.feasible.valid _ J.left).subset (mem_singleton_self _))
    J.first A.side.edge A.side.other.symm
  obtain ⟨z,rfl,rfl,rfl,hz⟩ := A.shape h.feasible J.left
  have ht : C.BasicKey s(u,v) t :=
    ⟨J.outer,g,C.single_nonbase h.feasible J.right J.second,J.contact⟩
  obtain ⟨α,hαt,hα,hall⟩ := C.exterior_vertex h.feasible J.left J.first ht.any J.outer
  have hα' := hall _ A.side.edge (.inr H.2)
  have hd := tri_distinct ((h.feasible.valid _ J.left).subset (mem_singleton_self _))
  rw [Sym2.mem_iff] at hα hα'
  have hαu : α = u := by grind only
  subst α
  have hz' : z ∉ k := fun hc => (A.targets h J B.edge).1 z hc (by simp)
  obtain ⟨c,hck,hcr⟩ := common_vertex_in_triangle B.triangle
    (by simp : k ∈ _) (by simp : s(u,z) ∈ _)
  obtain rfl := (Sym2.mem_iff.mp hcr).resolve_right (fun hh => hz' (hh ▸ hck))
  obtain ⟨q,hq,hq'⟩ := common_vertex_in_triangle J.contact
    (by simp : g ∈ _) (by simp : t ∈ _)
  obtain ⟨i,j,w,hf,hg,ht',_⟩ := named_contact J.contact rfl
  have hT := (h.feasible.valid _ J.right).subset (mem_singleton_self _)
  have hw := J.contact
  rw [hf,hg,ht',← book_sides] at hw
  have hn := tri_distinct hw
  have hcq : c ≠ q := by
    rw [hg,Sym2.mem_iff] at hq
    rw [ht',Sym2.mem_iff] at hq' hαt
    rw [Sym2.eq_iff] at hf
    grind only
  have heq : t = s(c,q) := Sym2.eq_of_ne_mem hcq hαt hq' (by simp) (by simp)
  exact J.outer (mem_union_left _ (IsFeasible.single_sub J.right
    (heq.symm ▸ triangle_ends hT B.edge J.second hck hq hcq)))

include hinj
theorem reject_hit (B : C.SideContact T g k b r)
    (hb : C.OrdinarySpoke b ∨ ∃ m, C.Calls b m)
    (U : C.SideBase S f e a' d' r') (hr' : r' ∉ extended G F) (hne : r ≠ r') : False := by
  obtain ⟨hbp,z,hzp,hzb,_⟩ := A.at_red h J B
  obtain ⟨P,hap⟩ := C.two_base_contacts_apart h hinj J.left A.main.edge U.edge A.main.other
    A.main.triangle U.triangle rfl rfl A.main.call U.call A.main.red U.red
    (.inl ⟨A.outer,rfl⟩) (.inl ⟨hr',rfl⟩) hne
  have hr't : r' ≠ t := fun he => A.join_shared h J B (he ▸ U.exterior hr')
  have hab : a' ≠ b := fun he => hap z hzp (he.symm ▸ hzb)
  have H := J.requests h U.contact B A.outer hr't (A.join_ne h J) hne.symm hab
  rcases hb with hb|⟨m,hm⟩
  · obtain ⟨i,hi,hbi,_⟩ := id hb
    have hd' : d' ∈ support i := by
      by_cases he : d' = b
      · exact he.symm ▸ hbi
      exact ((H.base_spoke h U.call hb (U.separate h J.left) he).at_book h.feasible hi hbi).1
    exact A.main.call.ordinary_target h J.left J.first A.main.red A.main.triangle hi
      (P.symm.at_ordinary h.feasible hi hd') (.inr (.inl hzp)) ⟨_,hbi,hzb⟩
  have hcl := H.two_bases h hinj U.call hm (.of_out hr') (.of_out hr') hab
  exact hbp (hm.same_if_clash h hinj A.main.call (C.calls_free h.feasible U.call)
    hcl (P.symm.clashes h.feasible) hzb hzp)

theorem force_spoke (B : C.SideContact T g k b s)
    (hb : C.OrdinarySpoke b) (hs : s ∉ extended G F) (hst : s ≠ t)
    (U : C.SideBase S f e a' d' r') (hr' : r' ∉ extended G F) (hne : r ≠ r') :
    d = b ∨ C.Opposed d b := by
  have hrs : r ≠ s := by
    rintro rfl
    exact A.reject_hit h hinj J B (.inl hb) U hr' hne
  have M := J.requests h A.side.contact B hs (A.join_ne h J) hst hrs (A.side.no_spoke hb)
  exact or_iff_not_imp_left.mpr fun H =>
    M.base_spoke h A.side.call hb (A.side.separate h J.left) H

theorem force_base (B : C.SideBase T g k b m s)
    (hs : s ∉ extended G F) (hst : s ≠ t)
    (U : C.SideBase S f e a' d' r') (hr' : r' ∉ extended G F) (hne : r ≠ r') :
    C.Clashes d m := by
  have hrs : r ≠ s := by
    rintro rfl
    exact A.reject_hit h hinj J B.contact (.inr ⟨_,B.call⟩) U hr' hne
  exact (J.retained_clash h hinj A.side B hs hst
    ⟨A.join_ne h J,hrs,(A.base_ne h J B.contact).symm⟩ (.outside A.outer)).flip

end LinkedBase
end Tuza.ColorPlan
