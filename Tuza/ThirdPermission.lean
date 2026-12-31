import Tuza.MultipleHits

/-! # Permission conditions at the exceptional contact (Lemma 17.1)

The long requester meets a released base H away from the demand,
with a different red. Collect the resulting restrictions at the
opposite single. An enabled regular site or a non-obligation at a
short spoke are the two rows where the paid permission is used.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


def NeedsPaid (C : ColorPlan G F) (T : Finset (Sym2 V)) (g f t : Sym2 V) :=
  (∃ m R, C.Regular T m R ∧ Disjoint R (supplement G F)) ∨
  (∃ k b r j, C.ShortSpoke T g k b r j ∧ ¬ C.Obligation g r {f,g,t})

structure SharedRules (C : ColorPlan G F) (S T : Finset (Sym2 V))
    (f g t d : Sym2 V) : Prop where
  required : ¬C.Dispensable T {f,g,t}
  noL : ∀ k r, ¬C.PriorityL T g k r
  noP : ¬C.PriorityP T g
  noHigh : ∀ k, ¬C.MultipleHigh T g k t
  noDouble : ∀ k, ¬C.DoubleLinked T g k
  noFan : ∀ a b c z i j, i ≠ j → ¬C.FanJoin a b c z i j S f t
  option : ∀ k, C.OptionSide T g k → C.ExteriorOption k t ∧
    (C.exteriorBases k).card ≤ 2 ∧ ∀ b l s, C.SideBase T g k b l s →
      s ∉ extended G F → s ≠ t → C.Clashes d l
  giant : ∀ k n b s j, C.Giant T g k n b s j → ∀ e a p r, C.SideBase T g e a p r →
    r ∉ extended G F → s = t ∨ r = t

namespace SharedR
variable (A : C.SharedR u v x w y z d l)
include h A

theorem no_paid (hw : C.OrdinarySpoke s(v,z)) :
    ¬ C.NeedsPaid (tri u w y) s(u,w) s(u,v) s(v,w) := by
  rintro (⟨m,R,L,hs⟩|⟨k,b,r,j,B,hb⟩)
  · exact A.no_regular h hw L hs
  have H : C.SideContact (tri u w y) s(u,w) k b r :=
    ⟨B.second,B.diff.symm,B.triangle,⟨_,B.book,B.spoke⟩,.inl B.outer⟩
  obtain rfl := A.spoke_red h hw H B.ordinary B.outer
  exact hb (.inr ⟨C.mem_basicTriangles.mpr ⟨A.join.contact,_,
    C.single_nonbase h.feasible A.join.left A.join.first,_,A.join.outer,insert_comm _ _ _⟩,by simp⟩)

include hinj

theorem no_high (X : C.MultipleHigh (tri u w y) s(u,w) k s(v,w)) : False :=
  A.red_ne (X.book_red h hinj A.join.flip A.third.contact A.outer (.inr ⟨_,A.third.call⟩))

theorem option_limit (B : C.OptionSide (tri u w y) s(u,w) k) :
    (C.exteriorBases k).card ≤ 2 := by
  by_contra! hc
  refine A.no_high h hinj (MultipleHigh.from_count A.join.right B.edge B.other ?_ (.inl hc))
  intro g hg hg' _
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp ht
  exact B.empty _ hg hg' r ⟨hr,p,hp,ht⟩

theorem rules :
    C.SharedRules (tri u v x) (tri u w y) s(u,v) s(u,w) s(v,w) d where
  required := A.indispensable h hinj
  noL _ _ := A.no_L h hinj
  noP := A.no_P h hinj
  noHigh _ := A.no_high h hinj
  noDouble _ B := A.red_ne (B.book_red h hinj A.join.flip A.third.contact (.inr ⟨_,A.third.call⟩))
  noFan _ _ _ _ _ _ hn B := A.red_ne
    (B.priority_base h hn A.third.edge A.third.other (A.third.exterior A.outer).2)
  option _ B := ⟨(A.BC h hinj B).1,A.option_limit h hinj B,(A.BC h hinj B).2.2⟩
  giant _ _ _ _ _ B _ _ _ _ U := A.no_giant_unshared h hinj B U

end SharedR

include h hinj in
theorem ThirdGrowth.permissions (A : C.ThirdGrowth S f g m r)
    (H : C.SideBase S f m a d r) (J : C.SideBase S f g b l t)
    (W : C.CommonContact S T f n t) (ht : t ∉ extended G F) :
    C.SharedRules S T f n t d ∧
    (∀ p, {g,p,r} ∈ triangles G → C.OrdinarySpoke p → ¬ C.NeedsPaid T n f t) := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Q⟩ :=
    A.shared_geometry h hinj H J W ht
  refine ⟨Q.rules h hinj,?_⟩
  intro p hp hs
  obtain ⟨z,he,_,hq,_⟩ := A.spoke_form h H hp hs
  rw [Sym2.eq_iff] at he
  subst p
  apply Q.no_paid h
  convert hs using 1
  rw [Sym2.eq_iff]
  grind only

end Tuza.ColorPlan
