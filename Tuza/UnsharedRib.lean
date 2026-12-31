import Tuza.UnsharedMatching

/-! # Ruling out the one off-slot referral at a giant with a single side base -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

variable {δ : V}

omit [DecidableEq V] [Fintype V] in
private theorem switch_rib (H : Rib α β γ δ u v) (K : Rib α β γ δ y z)
    (h : ¬Rib α β γ δ u y) : Rib α β γ δ u z ∧ Rib α β γ δ y v := by
  unfold Rib at *
  grind only

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.Giant S f e m a r i)
    (U : C.SideBase S f p q d l) (B : C.ShortSpoke T g k b l j)
    (hrt : r ≠ t) (hlt : l ≠ t)

include J h A U B hrt hlt

theorem no_referral (H : C.OriginalShort T g k) : False := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  have X := A.side h.feasible
  have Y := B.side_contact
  have Z := U.contact
  have hlr : l ≠ r := by
    rintro rfl
    have H := equal_arms hn X.side Y.side A.triangle B.triangle
      (X.out h.feasible J.right) (Y.out h.feasible J.left)
      (X.avoid_outer J.outer) (Y.avoid_outer J.outer) hrt
    exact (U.equal_position hn H (U.contact.out h.feasible J.right).1
      (U.no_spoke A.ordinary) (U.no_spoke B.ordinary) (A.side_on U)).2.1 rfl
  have hsp : a ∈ support j := by
    by_cases he : a = b
    · exact he.symm ▸ B.spoke
    have W := J.requests h X Y B.outer hrt hlt hlr.symm he
    exact ((W.spokes h A.ordinary B.ordinary).at_book h.feasible B.book B.spoke).1
  obtain rfl : p = e := A.side_on U hlr
  have H' := equal_arms hn Z.side Y.side U.triangle B.triangle
    (Z.out h.feasible J.right) (Y.out h.feasible J.left)
    (Z.avoid_outer J.outer) (Y.avoid_outer J.outer) hlt
  rcases H' with ⟨z,rfl,rfl,rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · obtain ⟨α,β,γ,δ,K⟩ := corners_of_book h.feasible B.book
    have hr := K.rib B.spoke B.off
    obtain ⟨o,n,c,he,rfl,rfl,_⟩ := named_contact A.triangle rfl
    have ha := K.rib hsp A.off
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hno : ¬ Rib α β γ δ u y := fun H =>
        (K.ordinary h.feasible H).off_single B.single B.second
      have hs := K.ordinary h.feasible (switch_rib ha hr hno).1
      exact B.outer (mem_union_left _ (in_old_support (mem_sdiff.mp hs.nonbase).1))
    have hr' : Rib α β γ δ z y := by unfold Rib at *; exact hr.symm
    have hs := K.ordinary h.feasible (switch_rib ha hr' (K.not_rib h.feasible U.call)).2
    have huz : G.Adj u z := triangle_subset_edges G B.triangle (by simp : s(u,z) ∈ _)
    have huc : G.Adj u c := triangle_subset_edges G A.triangle (by simp : s(u,c) ∈ _)
    have ht : {s(z,c),s(u,z),s(u,c)} ∈ triangles G := by
      rw [insert_comm,←tri_edges]
      exact triangle_mem G huz (hs.adj h.feasible) huc.symm
    exact C.no_two_loose h hs.nonbase ht (k := s(u,z)) (.inl ⟨B.outer,rfl⟩) A.tag
  have hwy : G.Adj w y := triangle_subset_edges G B.triangle (by simp : s(w,y) ∈ _)
  have hvy : G.Adj v y := triangle_subset_edges G U.triangle (by simp : s(v,y) ∈ _)
  have hvw : G.Adj v w := triangle_subset_edges G J.contact (by simp : s(v,w) ∈ _)
  have ht : {s(w,y),s(v,y),s(v,w)} ∈ triangles G := by
    rw [eq_swap (a := v) (b := y),eq_swap (a := v) (b := w),←tri_edges]
    exact triangle_mem G hwy hvy.symm hvw
  have hc := C.mem_baseTriangles (e := s(w,y)) |>.mpr ⟨ht,_,_,_,U.call,.inl J.outer,rfl⟩
  rw [H.2 _ B.second B.diff.symm] at hc
  exact notMem_empty _ hc

end PriorityJoin
end Tuza.ColorPlan
