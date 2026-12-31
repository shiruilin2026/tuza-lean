import Tuza.LinkedClash

/-! # The two common exterior additions, including opposite marks (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

structure DoubleLinked (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e : Sym2 V) : Prop where
  first : f ∈ S
  second : e ∈ S
  diff : e ≠ f
  both : Two fun r => C.ExteriorOption f r ∧ C.ExteriorOption e r

theorem DoubleLinked.flip (A : C.DoubleLinked S f e) : C.DoubleLinked S e f := by
  obtain ⟨r,s,hr,hs,hne⟩ := A.both
  exact ⟨A.second,A.first,A.diff.symm,r,s,hr.symm,hs.symm,hne⟩

include h hinj in
theorem MultipleLengths.double (A : C.MultipleLengths u v x)
    (hc : 2 ≤ (C.exteriorBases s(v,x)).card) :
    C.DoubleLinked (tri u v x) s(v,x) s(u,x) := by
  obtain ⟨hf,he,hef⟩ := A.arms h
  rw [← card_exteriorOptions A.single hf] at hc
  obtain ⟨r,s,hr,hs,hne⟩ := one_lt_card_iff.mp hc
  exact ⟨hf,he,hef,r,s,⟨mem_exteriorOptions.mp hr,mem_exteriorOptions.mp
    (A.shared_options h hinj hr)⟩,⟨mem_exteriorOptions.mp hs,mem_exteriorOptions.mp
    (A.shared_options h hinj hs)⟩,hne⟩

namespace DoubleLinked
variable (D : C.DoubleLinked S f e)
include D

theorem rows :
    ∃ a d p l r a' d' p' l' r', C.LinkedBase S f e a d p l r ∧
      C.LinkedBase S f e a' d' p' l' r' ∧ r ≠ r' := by
  obtain ⟨r,s,hr,hs,hne⟩ := D.both
  obtain ⟨_,_,_,_,A⟩ := linked_of_exterior D.second D.first D.diff hr.2 hr.1
  obtain ⟨_,_,_,_,B⟩ := linked_of_exterior D.second D.first D.diff hs.2 hs.1
  exact ⟨_,_,_,_,_,_,_,_,_,_,A,B,hne⟩

variable (J : C.PriorityJoin S T f g t)
include h hinj J

theorem book_red (B : C.SideContact T g k b s)
    (hb : (C.OrdinarySpoke b ∧ s ∉ extended G F) ∨ ∃ m, C.Calls b m) : s = t := by
  by_contra hst
  obtain ⟨a,d,p,l,r,a',d',p',l',r',A,A',hne⟩ := D.rows
  have hh := A.separate_targets h hinj A'.side A'.outer hne J.left
  have hh' := A'.separate_targets h hinj A.side A.outer hne.symm J.left
  rcases hb with ⟨hb,hs⟩|⟨m,hm⟩
  · obtain ⟨i,hi,hbi,_⟩ := id hb
    have hd : d ∈ support i := by
      rcases A.force_spoke h hinj J B hb hs hst A'.side A'.outer hne with rfl|H
      · exact hbi
      exact (H.at_book h.feasible hi hbi).1
    have hd' : d' ∈ support i := by
      rcases A'.force_spoke h hinj J B hb hs hst A.side A.outer hne.symm with rfl|H
      · exact hbi
      exact (H.at_book h.feasible hi hbi).1
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    exact hh.2 ⟨i,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hc⟩,zone_mem_of_support hd,
      zone_mem_of_support hd'⟩
  have U : C.SideBase T g k b m s := ⟨B.edge,B.other,B.triangle,hm,B.red⟩
  have hrs : r ≠ s := by
    rintro rfl
    exact A.reject_hit h hinj J B (.inr ⟨m,hm⟩) A'.side A'.outer hne
  have hrs' : r' ≠ s := by
    rintro rfl
    exact A'.reject_hit h hinj J B (.inr ⟨m,hm⟩) A.side A.outer hne.symm
  have h₁ := J.flip.retained_clash h hinj U A.side A.outer (A.join_ne h J)
    ⟨hst,hrs.symm,A.base_ne h J B⟩
    ((hh'.1.symm.clashes h.feasible).input_ok h.feasible A'.main.call B.red)
  have h₂ := J.flip.retained_clash h hinj U A'.side A'.outer (A'.join_ne h J)
    ⟨hst,hrs'.symm,A'.base_ne h J B⟩
    ((hh.1.symm.clashes h.feasible).input_ok h.feasible A.main.call B.red)
  exact Clashes.meet h.feasible (C.calls_free h.feasible hm) h₁.flip h₂.flip
    (A.side.apart h hinj A'.side A.outer A'.outer hne)

theorem indispensable : ¬ C.Dispensable T {f,g,t} := by
  intro hd
  obtain ⟨a,d,p,l,r,a',d',p',l',r',A,A',hne⟩ := D.rows
  have H := A'.separate_targets h hinj A.side A.outer hne.symm J.left
  have W : C.CommonContact S T f g t :=
    ⟨J.left,J.right,fun he => disjoint_left.mp (J.separate h.feasible) J.first (he ▸ J.first),
      J.first,J.second,.inl J.outer,J.contact⟩
  exact W.guard_pair h hinj J.outer hd A.side (A.main.exterior A.outer) H.1.symm A'.main.call

end DoubleLinked
end Tuza.ColorPlan
