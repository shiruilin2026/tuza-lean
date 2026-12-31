import Tuza.LinkedFull

/-! # The priority splits when there is only one common exterior red (§16) -/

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
include A J h hinj

theorem no_P (D : C.PriorityP T g) : False := by
  have K := J.flip
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := K.shape h.feasible
  obtain ⟨c,_,_,B⟩ := D.rows h.feasible K hn
  refine B.fixed_impossible h hinj A.side A.outer (A.join_ne h J) ?_
  exact fun he => (A.targets h J J.second).1 u (by simp) (by simp [he])

theorem no_L (D : C.PriorityL T g k s) : False :=
  A.join_ne h J (J.flip.force_L_red h hinj D A.side.edge A.side.other (A.side.exterior A.outer))

variable (U : C.SideBase S f e a' d' r') (hr' : r' ∉ extended G F) (hne : r ≠ r')
include U hr' hne

theorem BC (D : C.OptionSide T g k) :
    C.ExteriorOption k t ∧
    ∀ b m s, C.SideBase T g k b m s → s ∉ extended G F → s ≠ t → C.Clashes d m := by
  refine ⟨?_,fun _ _ _ B hs hst => A.force_base h hinj J B hs hst U hr' hne⟩
  obtain ⟨s,q,hs,hq,h₁⟩ := D.two
  obtain ⟨_,_,B⟩ := hs.side D.edge D.other
  obtain ⟨_,_,B'⟩ := hq.side D.edge D.other
  by_contra hn
  have hst : s ≠ t := by rintro rfl; exact hn hs
  have hqt : q ≠ t := by rintro rfl; exact hn hq
  exact Clashes.meet h.feasible (C.calls_free h.feasible A.side.call)
    (A.force_base h hinj J B hs.1 hst U hr' hne) (A.force_base h hinj J B' hq.1 hqt U hr' hne)
    (B.apart h hinj B' hs.1 hq.1 h₁)


end LinkedBase

namespace GuardLink
variable (J : C.GuardLink u v x w y) (hn : [u,v,w,x,y].Nodup)
include h J hn

theorem linked_align (A : C.LinkedBase (tri u v x) s(u,v) e a d p l r)
    (B : C.SideContact (tri u w y) s(u,w) k b r) :
    ∃ z, z ∉ [u,v,w,x,y] ∧ e = s(u,x) ∧ k = s(u,y) ∧ b = s(y,z) ∧
      a = s(x,z) ∧ r = s(u,z) := by
  obtain ⟨_,z,hzp,hzb,hzr⟩ := A.at_red h J B
  have h₁ := C.tip_outside h.feasible J.left J.first A.main.triangle
    (k := r) (.inl ⟨A.outer,rfl⟩) hzp hzr
  have h₂ := C.tip_outside h.feasible J.right B.edge B.triangle
    (k := r) (.inl ⟨A.outer,rfl⟩) hzb hzr
  have hz : z ∉ [u,v,w,x,y] := by
    simp only [List.mem_cons,List.not_mem_nil]
    rintro (rfl|rfl|rfl|rfl|rfl|hf)
    · exact h₁ ⟨_,by simpa using J.first,by simp⟩
    · exact h₁ ⟨_,by simpa using J.first,by simp⟩
    · exact h₂ ⟨_,by simpa using J.second,by simp⟩
    · exact h₁ ⟨_,by simpa using tip_edge u v z,by simp⟩
    · exact h₂ ⟨_,by simpa using tip_edge u w z,by simp⟩
    exact hf
  obtain ⟨α,β,γ,he,hb,hr,_⟩ := named_contact B.triangle rfl
  have he' := (show G.Adj α β from triangle_subset_edges G B.triangle
    (by rw [← he]; simp : s(α,β) ∈ _)).ne
  rw [hb,Sym2.mem_iff] at hzb
  rw [hr,Sym2.mem_iff] at hzr
  have hzg : z = γ := by grind only
  subst γ
  exact ⟨z,hz,A.side.align_red B hn he hb hr (by simp at hz ⊢; grind only)⟩

end GuardLink
end Tuza.ColorPlan
