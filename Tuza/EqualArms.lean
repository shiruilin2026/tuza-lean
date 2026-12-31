import Tuza.JoinedGeometry

/-! # The two configurations of a nonexceptional equal-red edge -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ : V}

def EqualArms (u v w x y : V) (e k a b r : Sym2 V) : Prop :=
  (∃ z, e = s(u,x) ∧ k = s(u,y) ∧ a = s(x,z) ∧ b = s(y,z) ∧ r = s(u,z) ∧
    z ∉ [u,v,w,x,y]) ∨
  (e = s(v,x) ∧ k = s(w,y) ∧ a = s(v,y) ∧ b = s(w,x) ∧ r = s(x,y))

theorem equal_arms (hn : [u,v,w,x,y].Nodup)
    (he : OffPriority u v x e) (hk : OffPriority u w y k)
    (ha : {e,a,r} ∈ triangles G) (hb : {k,b,r} ∈ triangles G)
    (ha' : a ∉ tri u w y ∧ r ∉ tri u w y)
    (hb' : b ∉ tri u v x ∧ r ∉ tri u v x)
    (hat : a ≠ s(v,w)) (hbt : b ≠ s(v,w)) (hrt : r ≠ s(v,w)) :
    EqualArms u v w x y e k a b r := by
  obtain ⟨i,j,z,rfl,rfl,rfl,heq⟩ := named_contact ha rfl
  obtain ⟨l,m,n,rfl,rfl,hr,heq'⟩ := named_contact hb rfl
  have h₁ := tri_distinct (heq ▸ ha : tri i j z ∈ triangles G)
  have h₂ := tri_distinct (heq' ▸ hb : tri l m n ∈ triangles G)
  clear ha hb heq heq'
  suffices (s(i,j) = s(u,x) ∧ s(l,m) = s(u,y) ∧ s(i,z) = s(x,z) ∧ s(l,n) = s(y,z) ∧
      s(j,z) = s(u,z) ∧ z ∉ [u,v,w,x,y]) ∨
      (s(i,j) = s(v,x) ∧ s(l,m) = s(w,y) ∧ s(i,z) = s(v,y) ∧ s(l,n) = s(w,x) ∧
        s(j,z) = s(x,y)) by
    exact this.imp_left fun h => ⟨z,h⟩
  simp only [OffPriority,book_sides,mem_insert,mem_singleton,ne_eq,Sym2.eq_iff,
    List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at *
  grind (splits := 32) only

theorem SideBase.equal_position (U : C.SideBase (tri u v x) s(u,v) p q d l)
    (hn : [u,v,w,x,y].Nodup) (H : EqualArms u v w x y e k a b r)
    (ho : q ∉ tri u w y) (hqa : q ≠ a) (hqb : q ≠ b)
    (hside : l ≠ r → p = e) : p = e ∧ l ≠ r ∧ l ≠ s(v,w) := by
  have hp := U.contact.side
  obtain ⟨i,j,z,rfl,rfl,rfl,_⟩ := named_contact U.triangle rfl
  clear U
  rcases H with ⟨n,rfl,rfl,rfl,rfl,rfl,hn'⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    simp only [OffPriority,book_sides,mem_insert,mem_singleton,ne_eq,Sym2.eq_iff,
      List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at *
    grind only

include h in
theorem PriorityJoin.equal_position (J : C.PriorityJoin S T f g t)
    (A : C.Giant S f e m a r i) (B : C.Giant T g k n b r j)
    (hrt : r ≠ t) (U : C.SideBase S f p q d l) : p = e ∧ l ≠ r ∧ l ≠ t := by
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := J.shape h.feasible
  have X := A.side h.feasible
  have Y := B.side h.feasible
  have H := equal_arms hn X.side Y.side A.triangle B.triangle
    (X.out h.feasible J.right) (Y.out h.feasible J.left)
    (X.avoid_outer J.outer) (Y.avoid_outer J.outer) hrt
  exact U.equal_position hn H (U.contact.out h.feasible J.right).1
    (U.no_spoke A.ordinary) (U.no_spoke B.ordinary) (A.side_on U)

end Tuza.ColorPlan

