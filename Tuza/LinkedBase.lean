import Tuza.MultipleRegular
import Tuza.UnsharedBase

/-! # Two exterior additions with a common red on distinct demands (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure LinkedBase (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e a d p l r : Sym2 V) :
    Prop where
  side : C.SideBase S f e a d r
  main : C.SideBase S e f p l r
  outer : r ∉ extended G F

theorem linked_of_exterior (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (U : C.ExteriorOption e r) (V : C.ExteriorOption f r) :
    ∃ a d p l, C.LinkedBase S f e a d p l r := by
  obtain ⟨a,d,A⟩ := U.side he hef
  obtain ⟨p,l,B⟩ := V.side hf hef.symm
  exact ⟨a,d,p,l,A,B,U.1⟩

namespace LinkedBase
variable (A : C.LinkedBase S f e a d p l r)
include A

theorem distinct : a ≠ p := by
  rintro rfl
  have h₁ := A.side.triangle
  have h₂ := A.main.triangle
  rw [insert_comm] at h₁ h₂
  exact A.side.other (partner_of_same_red h₁ h₂)

omit A in
theorem shape (A : C.LinkedBase (tri u v x) s(u,v) s(u,x) a d p l r)
    (hf : IsFeasible (triangles G) F) (hs : {tri u v x} ∈ F) :
    ∃ z, r = s(u,z) ∧ a = s(x,z) ∧ p = s(v,z) ∧ z ∉ [u,v,x] := by
  have hn := tri_distinct ((hf.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨c,hcr,hce,hall⟩ := C.exterior_vertex hf hs A.side.edge
    (.inr (A.side.exterior A.outer).2) A.outer
  have hcf := hall _ A.main.edge (.inr (A.main.exterior A.outer).2)
  rw [Sym2.mem_iff] at hce hcf
  have hcu : c = u := by grind only
  subst c
  obtain ⟨z,rfl⟩ := mk_from_mem hcr
  have he := A.side
  have hm := A.main
  have hz : z ∉ [u,v,x] := by
    have hu := (show G.Adj u z from triangle_subset_edges G he.triangle (by simp : s(u,z) ∈ _)).ne
    have hv : z ≠ v := fun hh => (he.contact.out hf hs).2 (by rw [hh]; exact hm.edge)
    have hx : z ≠ x := fun hh => (he.contact.out hf hs).2 (by rw [hh]; exact he.edge)
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  simp at hz
  rw [eq_swap (a := u) (b := x)] at he
  rw [eq_swap (a := u) (b := v)] at hm
  exact ⟨z,rfl,he.tip_form (by grind only),hm.tip_form (by grind only),by simpa using hz⟩

include h
theorem targets (J : C.PriorityJoin S T f g t) (hk : k ∈ T) :
    Apart k a ∧ ∃ z ∈ p, z ∈ a ∧ z ∈ r ∧ z ∉ k := by
  obtain ⟨u,v,x,rfl,rfl,rfl⟩ := triangle_common_order
    ((h.feasible.valid _ J.left).subset (mem_singleton_self _))
    J.first A.side.edge A.side.other.symm
  obtain ⟨z,rfl,rfl,rfl,hz⟩ := A.shape h.feasible J.left
  have hT := (h.feasible.valid _ J.right).subset (mem_singleton_self _)
  obtain ⟨q,hq,hq'⟩ := common_vertex_in_triangle J.contact (by simp : s(u,v) ∈ _) (by simp : g ∈ _)
  have hn := tri_distinct ((h.feasible.valid _ J.left).subset (mem_singleton_self _))
  have h₁ := A.main.contact.out h.feasible J.right
  simp at hz
  rw [Sym2.mem_iff] at hq
  have hz' : z ∉ k := by
    intro hkz
    have hh := triangle_ends hT J.second hk hq' hkz (by grind only)
    rcases hq with hq|hq
    · exact h₁.2 (hq ▸ hh)
    exact h₁.1 (hq ▸ hh)
  have hx : x ∉ k := by
    intro hkx
    have hh := triangle_ends hT J.second hk hq' hkx (by grind only)
    exact disjoint_left.mp (J.separate h.feasible)
      (show s(q,x) ∈ tri u v x by rcases hq with hq|hq <;> simp [book_sides,hq]) hh
  refine ⟨?_,z,by simp,by simp,by simp,hz'⟩
  intro c hc hc'
  rw [Sym2.mem_iff] at hc'
  grind only

theorem join_ne (J : C.PriorityJoin S T f g t) : r ≠ t :=
  fun he => (he ▸ A.main.exterior A.outer : C.ExteriorOption f t).not_join h J

theorem base_ne (J : C.PriorityJoin S T f g t) (B : C.SideContact T g k b s) : b ≠ a := by
  obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle B.triangle (by simp : k ∈ _) (by simp : b ∈ _)
  exact fun he => (A.targets h J B.edge).1 v hv (he ▸ hv')

theorem at_red (J : C.PriorityJoin S T f g t) (B : C.SideContact T g k b r) :
    b ≠ p ∧ ∃ z ∈ p, z ∈ b ∧ z ∈ r := by
  obtain ⟨_,z,hzp,_,hzr,hzk⟩ := A.targets h J B.edge
  have hne : b ≠ p := by
    rintro rfl
    have h₁ := A.main.triangle
    have h₂ := B.triangle
    rw [insert_comm] at h₁ h₂
    exact disjoint_left.mp (J.separate h.feasible) J.first
      (partner_of_same_red h₂ h₁ ▸ B.edge)
  refine ⟨hne,z,hzp,?_,hzr⟩
  obtain ⟨α,β,γ,he,hb,hr,_⟩ := named_contact B.triangle rfl
  rw [he,Sym2.mem_iff] at hzk
  rw [hr,Sym2.mem_iff] at hzr
  rw [hb,Sym2.mem_iff]
  grind only

include hinj
theorem separate_targets (U : C.SideBase S f e a' d' r')
    (hr' : r' ∉ extended G F) (hne : r ≠ r') (hs : {S} ∈ F) :
    C.Paired l d' ∧ ¬ ∃ i ∈ books F, d ∈ C.zone i ∧ d' ∈ C.zone i := by
  have P := C.two_base_contacts h hinj hs A.main.edge U.edge A.main.other
    A.main.triangle U.triangle rfl rfl A.main.call U.call A.main.red U.red
    (.inl ⟨A.outer,rfl⟩) (.inl ⟨hr',rfl⟩) hne
  refine ⟨P,?_⟩
  rintro ⟨i,hi,hd,hd'⟩
  have P' : C.Paired d d' := ⟨A.side.apart h hinj U A.outer hr' hne,i,hi,hd,hd'⟩
  obtain rfl := P'.symm.unique h.feasible P.symm
  exact A.distinct (A.side.call.same_input A.main.call h.feasible hinj)

end LinkedBase
end Tuza.ColorPlan
