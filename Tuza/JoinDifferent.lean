import Tuza.JoinCrossRow

/-! # Nonexceptional adjacency of two members of U', Lemma 9.2(1) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}
variable {δ : V}

theorem Giant.end_tip (A : C.Giant S f s(v,x) m a r i) (hv : ¬ OnGroup i v) :
    ∃ z, a = s(x,z) ∧ r = s(v,z) := by
  obtain ⟨l,p,z,he,rfl,rfl,_⟩ := named_contact A.triangle rfl
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (hv ⟨_,A.spoke,by simp⟩).elim
  · exact ⟨z,rfl,rfl⟩

namespace PriorityJoin
include h in
theorem cross_misses (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
    (K : C.Corners i α β γ δ)
    (B : C.Giant (tri u w y) s(u,w) s(w,y) n b s i) (hc : C.Calls s(v,y) d) :
    ¬ OnGroup i v := by
  intro hv
  have hvw := triangle_subset_edges G J.contact (by simp : s(v,w) ∈ _)
  have hw := exterior_miss B.book hvw J.outer hv
  obtain ⟨z,rfl,rfl⟩ := B.end_tip hw
  exact K.no_outer h hc hv (K.rib B.spoke B.off) hvw J.outer
    (triangle_subset_edges G B.triangle (by simp)) B.outer

include h in
theorem cross_impossible (J : C.PriorityJoin (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w))
    (A : C.Giant (tri u v x) s(u,v) s(v,x) m a r i)
    (B : C.Giant (tri u w y) s(u,w) s(w,y) n b s i)
    (hrt : r ≠ s(v,w)) (hst : s ≠ s(v,w)) (hn : [u,v,w,x,y].Nodup)
    (hd : C.Calls s(v,y) d) (hl : C.Calls s(w,x) l) : False := by
  obtain ⟨α,β,γ,δ,K⟩ := corners_of_book h.feasible A.book
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  have hv := J.cross_misses h K B hd
  have hw := J'.cross_misses h K A hl
  obtain ⟨z,rfl,rfl⟩ := A.end_tip hv
  obtain ⟨p,rfl,rfl⟩ := B.end_tip hw
  have hz := (A.side h.feasible).outer_tip h J (B.quiet h) A.outer hrt hn
    (Sym2.eq_swap (a := v) (b := x)) rfl rfl
  have hp := (B.side h.feasible).outer_tip h J' (A.quiet h) B.outer
    (by rw [Sym2.eq_swap (a := w) (b := v)]; exact hst) hn' (Sym2.eq_swap (a := w) (b := y)) rfl rfl
  have hvz := triangle_subset_edges G A.triangle (by simp : s(v,z) ∈ _)
  have hwp := triangle_subset_edges G B.triangle (by simp : s(w,p) ∈ _)
  have hyz : y ≠ z := by simp at hz; grind only
  have hxp : x ≠ p := by simp at hp; grind only
  rcases K.positions (show OnGroup i x from ⟨_,A.spoke,by simp⟩)
      (show OnGroup i y from ⟨_,B.spoke,by simp⟩)
      (K.rib A.spoke A.off) (K.rib B.spoke B.off) hyz hxp
      (K.no_base h hd hv hvz A.outer) with ⟨_,heq⟩|⟨_,heq⟩
  · exact J.cross_row h hn hz A.book heq hv A.outer hvz hd
  exact J'.cross_row h hn' hp B.book heq hw B.outer hwp hl

include h in
theorem equal_red (J : C.PriorityJoin S T f g t)
    (A : C.Giant S f e m a r i) (B : C.Giant T g k n b s j)
    (hrt : r ≠ t) (hst : s ≠ t) : r = s := by
  by_contra hrs
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  obtain rfl := J.spokes h A B hrt hst hrs
  obtain ⟨_,_,_,_,U⟩ := A.side_exists h.feasible
  obtain ⟨_,_,_,_,V⟩ := B.side_exists h.feasible
  obtain ⟨rfl,hq,_⟩ := J.forced_join h A B hrt hst hrs hn U
  have J' := J.flip
  rw [Sym2.eq_swap (a := v) (b := w)] at J'
  have hn' : [u,w,v,y,x].Nodup := by simp at hn ⊢; grind only
  obtain ⟨rfl,hq',_⟩ := J'.forced_join h B A (by rw [Sym2.eq_swap (a := w) (b := v)]; exact hst)
    (by rw [Sym2.eq_swap]; exact hrt) (Ne.symm hrs) hn' V
  have hu := U.call
  have hv := V.call
  rw [hq,Sym2.eq_swap] at hu
  rw [hq',Sym2.eq_swap] at hv
  exact J.cross_impossible h A B hrt hst hn hv hu

include h hinj in
theorem merged_first (J : C.PriorityJoin S T f g t)
    (A : C.Giant S f e m a r i) (B : C.Giant T g k n b s j)
    (hrt : r ≠ t) (hst : s ≠ t) :
    r = s ∧
    (∃ X ∈ C.baseTriangles e, ∀ p ∈ S, p ≠ f → ∀ Y ∈ C.baseTriangles p, p = e ∧ Y = X) ∧
    (∃ X ∈ C.baseTriangles k, ∀ p ∈ T, p ≠ g → ∀ Y ∈ C.baseTriangles p, p = k ∧ Y = X) := by
  obtain rfl := J.equal_red h A B hrt hst
  exact ⟨rfl,J.equal_unique h hinj A B hrt,J.flip.equal_unique h hinj B A hst⟩

end PriorityJoin
end Tuza.ColorPlan

