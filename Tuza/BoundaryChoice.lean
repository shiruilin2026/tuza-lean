import Tuza.BoundaryTips

/-! # The two boundary tips at a common terminal -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}

def BoundaryChoice (C : ColorPlan G F) (a b x : V) : Prop :=
  ∃ u r, C.Boundary a b x u r ∧ r ∉ extended G F ∧
    (Two (C.Reach a b x) ∨ C.BasicKey s(a,b) s(a,u))

include h in
theorem OrdinaryPair.choice (A : C.OrdinaryPair a b x) (hs : {tri a b x} ∈ F) :
    C.BoundaryChoice a b x := by
  obtain ⟨u,v,⟨r,hu⟩,hv,hn⟩ := A.basic_neighbors h hs
  refine ⟨u,r,hu.boundary hv.option hn,hu.2.1,?_⟩
  rcases A with (H|H)|⟨hb,⟨i,hi⟩,hq⟩|⟨hb,⟨i,hi⟩,hp⟩
  · rcases H with ⟨hp,hq,_⟩|⟨hw,hfix,_⟩|⟨_,hfix,hl⟩
    · exact .inl (hp.boundary hq.options)
    · right
      have hx := (hfix u).mp ⟨r,hu⟩
      subst u
      exact (C.fan_basic_keys h hs hw ⟨r,hu⟩).1
    · obtain ⟨m,n,⟨⟨s,hm⟩,hmv⟩,⟨⟨t,ht⟩,hnv⟩,hmn⟩ := hl.two_avoiding v
      exact .inl ⟨m,n,⟨s,hm.boundary hv.option hmv⟩,⟨t,ht.boundary hv.option hnv⟩,hmn⟩
  · exact .inl (H.left.boundary H.right.options)
  · exact .inl ((add_mark h hs hb hi).reach hq)
  · exact .inl (hp.boundary (add_mark h (by rw [tri_swap]; exact hs) hb hi))

include h in
theorem NonbasePair.choice (A : C.NonbasePair a b x) (hs : {tri a b x} ∈ F) :
    C.ReservedFirst a b x ∨ C.BoundaryChoice a b x := by
  rcases A with A|A|A
  · exact .inr (A.choice h hs)
  · exact .inl A
  have hp := A.long.first_two
  have hq := A.open_two h.feasible
  obtain ⟨u,_,⟨r,hu⟩,_⟩ := A.long.first_two
  obtain ⟨_,hv,hne⟩ := hq.avoid u
  exact .inr ⟨u,r,hu.boundary hv hne.symm,hu.2.1,.inl (hp.boundary hq)⟩

theorem NonbasePair.available (A : C.NonbasePair a b x)
    (ho : IsOptimal (triangles G) F) (hs : {tri a b x} ∈ F) : ∃ u r, C.Boundary a b x u r := by
  rcases A.choice ho hs with hr|⟨u,r,hw,_⟩
  · obtain ⟨u,_,⟨r,hw⟩,_⟩ := hr.open_two ho.feasible
    exact ⟨u,r,hw.complete hr.long.first_two⟩
  exact ⟨u,r,hw⟩

end Tuza.ColorPlan
