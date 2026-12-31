import Tuza.BoundaryChoice

/-! # Joining consecutive pairs before filling the two reserve demands -/
namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

include M h hn
theorem join_boundary (L : C.OmittedSet E)
    (A : C.NonbasePair a b x) (B : C.NonbasePair b c z) :
    ∃ u v r s, C.Boundary b a x u r ∧ C.Boundary b c z v s ∧ u ≠ v ∧ C.Separate r s := by
  have hs : {tri b a x} ∈ F := by rw [tri_swap]; exact M.abx
  rcases A.flip.choice h hs with ha|⟨u,r,hu,hr,ha⟩
  · obtain ⟨v,s,hv⟩ := B.available h M.bcz
    obtain ⟨u,r,hw,hn',hsep⟩ := M.reserve_avoid h hn ha hv.1
    exact ⟨u,v,r,s,hw.complete ha.long.first_two,hv,hn',hsep⟩
  rcases B.choice h M.bcz with hb|⟨v,s,hv,hs',hb⟩
  · obtain ⟨v,s,hw,hn',hsep⟩ := M.spin.spin.swapAB.reserve_avoid h hn.spin.spin.swapAB hb hu.1
    exact ⟨u,v,r,s,hu,hw.complete hb.long.first_two,hn'.symm,hsep.flip⟩
  rcases ha with ha|ha
  · obtain ⟨t,⟨k,hk⟩,hne⟩ := ha.avoid v
    exact ⟨t,v,k,s,hk,hv,hne,(Separate.of_out hs').flip⟩
  rcases hb with hb|hb
  · obtain ⟨t,⟨k,hk⟩,hne⟩ := hb.avoid u
    exact ⟨u,t,r,k,hu,hk,hne.symm,.of_out hr⟩
  have hba : s(b,a) ∈ E := by rw [Sym2.eq_swap]; exact M.ab
  exact ⟨u,v,r,s,hu,hv,L.fixed_ne hba M.bc (tri_distinct M.abc).2.2.symm ha hb,.of_out hr⟩

end Tuza.ColorPlan.ThreeFrame
