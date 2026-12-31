import Tuza.PriorityLJoin

/-! # The paired exterior contacts of class P at an adjacency -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)}
    {e f g k r s t a b p q d l m n : Sym2 V}
    {u v w x y c : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure TwinRows (C : ColorPlan G F) (u v w x y c : V) (d l : Sym2 V) : Prop where
  join : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w)
  distinct : [u, v, w, x, y].Nodup
  outer : s(x, c) ∉ extended G F
  left : C.SideBase (tri u v x) s(u, v) s(u, x) s(u, c) d s(x, c)
  right : C.SideBase (tri u v x) s(u, v) s(v, x) s(v, c) l s(x, c)

theorem PriorityP.rows (A : C.PriorityP (tri u v x) s(u, v))
    (hf : IsFeasible (triangles G) F)
    (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (hn : [u, v, w, x, y].Nodup) : ∃ c d l, C.TwinRows u v w x y c d l := by
  obtain ⟨c,d,l,ho,X,Y⟩ := A.shape hf J.left
  exact ⟨c,d,l,J,hn,ho,X,Y⟩

namespace TwinRows
variable (R : C.TwinRows u v w x y c d l)
include R

theorem tip_out (hf : IsFeasible (triangles G) F) : c ≠ u ∧ c ≠ w ∧ c ≠ y := by
  have hn := (R.left.contact.out hf R.join.right).1
  have huc := (show G.Adj u c from triangle_subset_edges G R.left.triangle
    (by simp : s(u, c) ∈ _)).ne
  exact ⟨huc.symm,fun hh => hn (by rw [hh]; exact R.join.second),
    fun hh => hn (by rw [hh]; exact tip_edge _ _ _)⟩

theorem misses (hf : IsFeasible (triangles G) F) (hk : k ∈ tri u w y) :
    Apart k s(x, c) ∧ Apart k s(v, c) := by
  have hn := R.distinct
  simp at hn
  have hc := R.tip_out hf
  constructor <;> intro z hz hz' <;> have hv := endpoint_of_tri hk hz <;>
    rw [Sym2.mem_iff] at hz' <;> grind only

theorem away : s(x, c) ≠ s(v, w) := by
  have hn := R.distinct
  simp at hn
  rw [ne_eq,Sym2.eq_iff]
  grind only

theorem inputs (hf : IsFeasible (triangles G) F) (hi : C.DistinctInputs) : Apart d l := by
  have hn := R.distinct
  simp at hn
  have hne : d ≠ l := by
    intro hh
    subst l
    have he := R.left.call.same_input R.right.call hf hi
    rw [Sym2.eq_iff] at he
    grind only
  by_contra ha
  exact R.left.call.bases_apart R.right.call hf hne ha c (by simp) (by simp)

include h hinj in
theorem fixed_impossible (B : C.SideBase (tri u w y) s(u, w) k b p s)
    (hs : s ∉ extended G F) (hst : s ≠ s(v, w)) (hb : b ≠ s(u, c)) : False := by
  obtain ⟨h₁,h₂⟩ := R.misses h.feasible B.edge
  have hsr := B.avoid_red h₁
  exact R.join.no_two_retained h hinj R.left R.right B hs hst
    ⟨R.away,hsr.symm,hb.symm⟩ ⟨R.away,hsr.symm,(B.avoid_base h₂).symm⟩
    (R.inputs h.feasible hinj) (.inr R.outer)

include h hinj in
theorem other_side (B : C.ExteriorOption s(w, y) s) (hst : s ≠ s(v, w)) : False := by
  have hn := R.distinct
  simp at hn
  obtain ⟨b,p,D⟩ := B.side (S := tri u w y) (f := s(u, w)) (by simp [tri])
    (by rw [ne_eq,Sym2.eq_iff]; grind only)
  refine R.fixed_impossible h hinj D B.1 hst (D.avoid_base ?_)
  have hc := R.tip_out h.feasible
  intro z hz hz'
  rw [Sym2.mem_iff] at hz hz'
  grind only

include h hinj in
theorem against_BC (B : C.PriorityBC (tri u w y) s(u, w)) : False := by
  obtain ⟨k,hk,hkg,hb⟩ := B.options
  have hn := R.distinct
  simp at hn
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hk
  rcases hk.resolve_left hkg with rfl|rfl
  · have forced (s) (hs : C.ExteriorOption s(u, y) s) :
        {s(u, y),s(u, c),s} ∈ triangles G := by
      obtain ⟨b,p,D⟩ := hs.side (tip_edge u w y) hkg
      have hst : s ≠ s(v, w) := D.avoid_red (by
        intro z hz hz'
        rw [Sym2.mem_iff] at hz hz'
        grind only)
      have he : b = s(u, c) := by_contra fun hb => R.fixed_impossible h hinj D hs.1 hst hb
      exact he ▸ D.triangle
    obtain ⟨s,t,hs,ht,hne⟩ := hb
    exact hne (partner_of_same_red
      (show {s(u, y),s,s(u, c)} ∈ triangles G by rw [pair_comm]; exact forced s hs)
      (show {s(u, y),t,s(u, c)} ∈ triangles G by rw [pair_comm]; exact forced t ht))
  obtain ⟨s,hs,hne⟩ := hb.avoid s(v, w)
  exact R.other_side h hinj hs hne

end TwinRows

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (A : C.PriorityP S f)
include J A h hinj

theorem no_P_BC (B : C.PriorityBC T g) : False := by
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨_,_,_,R⟩ := A.rows h.feasible J hn
  exact R.against_BC h hinj B

theorem no_P_P (B : C.PriorityP T g) : False := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain ⟨_,_,_,R⟩ := A.rows h.feasible J hn
  obtain ⟨s,D',D''⟩ := B.both
  have hn' := hn
  simp at hn'
  obtain ⟨a,p,U⟩ := D'.side (f := s(u, w)) (tip_edge u w y)
    (by rw [ne_eq,Sym2.eq_iff]; grind only)
  have hst : s ≠ s(v, w) := U.avoid_red (by
    intro z hz hz'
    rw [Sym2.mem_iff] at hz hz'
    grind only)
  exact R.other_side h hinj D'' hst

end PriorityJoin
end Tuza.ColorPlan
