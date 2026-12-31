import Tuza.BaseGuardTips

/-! # Exterior base contacts opposite a dispensable incidence (Lemma 13.6) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {f g a d r b e s p l t q k m : Sym2 V}
    {u v w x y z i j c : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (J : C.GuardLink u v x w y) (B : C.GuardCertificate u v x w y a d r b e s)
    (hn : [u,v,w,x,y].Nodup)

namespace GuardCertificate
include h hinj J B hn

theorem outer_red (U : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (ht : t ∉ extended G F) : t = s(v,w) ∨ t = s(x,y) := by
  obtain ⟨i,j,z,he,hp,ht',htri⟩ := named_contact U.triangle rfl
  have hu : {s(v,x),p,t} = tri v x z := by
    rw [htri]
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    rw [book_sides, book_sides, eq_swap (a := x) (b := v), pair_comm (s(x,z))]
  have hz := B.outer_tip h hinj J hn U ht hu
  have htvy : t ≠ s(v,y) := by
    rintro rfl
    have hwy : s(w,y) ∈ tri u w y := by simp [book_sides]
    have h₁ : G.Adj w y := triangle_subset_edges G
      ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) hwy
    have h₂ : G.Adj v w := triangle_subset_edges G J.contact (by simp : s(v,w) ∈ _)
    have h₃ : G.Adj v y := triangle_subset_edges G U.triangle (by simp : s(v,y) ∈ _)
    have hw : {s(w,y),s(v,w),s(v,y)} ∈ triangles G := by
      rw [insert_comm, pair_comm (s(w,y)), ← book_sides]
      exact triangle_mem G h₂ h₁ h₃.symm
    exact C.no_two_loose h (C.single_nonbase h.feasible J.right hwy) hw
      (.inl ⟨J.outer,rfl⟩) (.inl ⟨ht,rfl⟩)
  have hpw := U.contact.avoid_outer J.outer
  subst p t
  clear * - hpw htvy he hn hz
  simp only [ne_eq,Sym2.eq_iff,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at *
  grind only

theorem outer_only (U : C.SideBase (tri u v x) s(u,v) s(v,x) p l t)
    (ht : t ∉ extended G F) (hempty : C.basicTriangles s(u,x) = ∅) : t = s(v,w) := by
  rcases B.outer_red h hinj J hn U ht with ht'|rfl
  · exact ht'
  have hx := tip_edge u v x
  have hy := tip_edge u w y
  have h₁ : G.Adj u x := triangle_subset_edges G
    ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) hx
  have h₂ : G.Adj u y := triangle_subset_edges G
    ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) hy
  have h₃ : G.Adj x y := triangle_subset_edges G U.triangle (by simp : s(x,y) ∈ _)
  have hm := C.mem_basicTriangles.mpr ⟨triangle_mem G h₁ h₃ h₂.symm,
    s(u,y),C.single_nonbase h.feasible J.right hy,_,ht,book_sides ..⟩
  rw [hempty] at hm
  exact (notMem_empty _ hm).elim

theorem unique (U : C.SideBase (tri u v x) s(u,v) f p l t)
    (W : C.SideBase (tri u v x) s(u,v) f q k m)
    (ht : t ∉ extended G F) (hm : m ∉ extended G F)
    (hempty : f = s(v,x) → C.basicTriangles s(u,x) = ∅) : t = m := by
  rcases U.contact.side with rfl|rfl
  · exact B.inner_unique h hinj J hn U W ht hm
  · exact (B.outer_only h hinj J hn U ht (hempty rfl)).trans
      (B.outer_only h hinj J hn W hm (hempty rfl)).symm

end GuardCertificate

include h hinj in
/-- Lemma 13.6(ii), with the addition count measured in triangles. -/
theorem CommonContact.guard_options (W : C.CommonContact S T f g t) (ht : t ∉ extended G F)
    (hd : C.Dispensable T {f,g,t}) (he : e ∈ S) (hef : e ≠ f)
    (hempty : ∀ k ∈ S, k ≠ f → k ≠ e → C.basicTriangles k = ∅) :
    (C.exteriorBases e).card ≤ 1 := by
  rw [← card_exteriorOptions W.first he]
  refine card_le_one.mpr ?_
  intro r hr m hm
  have h₁ := mem_exteriorOptions.mp hr
  have h₂ := mem_exteriorOptions.mp hm
  obtain ⟨a,d,U⟩ := h₁.side he hef
  obtain ⟨b,l,Z⟩ := h₂.side he hef
  have L := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := L.shape h.feasible
  rw [← book_sides] at hd
  obtain ⟨_,_,_,_,_,_,A⟩ := GuardLink.certificate L h hinj hd
  apply A.unique h hinj L hn U Z h₁.1 h₂.1
  intro he'
  subst e
  apply hempty _ (tip_edge u v x)
  all_goals simp at hn; rw [ne_eq,Sym2.eq_iff]; grind only

end Tuza.ColorPlan
