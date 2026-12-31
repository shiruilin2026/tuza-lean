import Tuza.OrdinaryPair

/-! # Lists obtained by requesting at most one mark on a single -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E S : Finset (Sym2 V)}
    {a b c x y z : V} {e f g k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {p q : V → Prop} {R R' : Finset (Sym2 V)} {r : Sym2 V} {u : V}

/-- A possible extra option on the first demand. Its companion stays
basic, with at least two options. -/
def FirstMark (C : ColorPlan G F) (a b x : V) (r : Sym2 V) : Prop :=
  r ∈ C.marks ∧ (∃ u, C.OpenTip a x u r) ∧ (∃ u, C.HasBasicTip a x u) ∧
    Two (C.HasBasicTip b x)

/-- The finite set R records the required exposures, including their
positions. Only a subset of the available tips needs to be used. -/
structure ChosenPair (C : ColorPlan G F) (a b x : V) (p q : V → Prop)
    (R : Finset (Sym2 V)) : Prop where
  lists : ListPair p q
  left : ∀ u, p u → C.TipsIn R a x u
  right : ∀ u, q u → C.TipsIn R b x u
  size : R.card ≤ 1
  info : ∀ r ∈ R, C.FirstMark a b x r ∨ C.FirstMark b a x r

theorem ChosenPair.flip (A : C.ChosenPair a b x p q R) : C.ChosenPair b a x q p R :=
  ⟨A.lists.swap,A.right,A.left,A.size,fun r hr => (A.info r hr).symm⟩

theorem ChosenPair.basic (hp : ListPair (C.HasBasicTip a x) (C.HasBasicTip b x)) :
    C.ChosenPair a b x (C.HasBasicTip a x) (C.HasBasicTip b x) ∅ :=
  ⟨hp,fun _ ht => .inl ht,fun _ ht => .inl ht,by simp,by simp⟩

theorem TipsIn.weaken (hu : C.TipsIn R a x u) (hs : R ⊆ R') :
    C.TipsIn R' a x u := by
  rcases hu with h|⟨t,ht,hw⟩
  · exact .inl h
  · exact .inr ⟨t,hs ht,hw⟩

include h in
theorem FirstMark.choose (A : C.FirstMark a b x r) (hs : {tri a b x} ∈ F) :
    ∃ p, C.ChosenPair a b x p (C.HasBasicTip b x) {r} ∧ Two p := by
  obtain ⟨hr,⟨w,hw⟩,⟨v,hv⟩,ht⟩ := A
  have hm : C.HasMarkedTip a x w := ⟨r,hr,hw⟩
  have hn : v ≠ w := fun heq =>
    hm.not_basic h hs (tip_edge _ _ _) (tip_edge _ _ _) (heq ▸ hv)
  have h2 : Two (C.TipsIn {r} a x) :=
    ⟨v,w,.inl hv,.inr ⟨r,by simp,hw⟩,hn⟩
  refine ⟨_,⟨.ordinary h2 ht,fun _ h => h,fun _ h => .inl h,by simp,?_⟩,h2⟩
  intro s hs
  rw [mem_singleton.mp hs]
  exact .inl ⟨hr,⟨w,hw⟩,⟨v,hv⟩,ht⟩

def TwoDemands (C : ColorPlan G F) (a b x : V) : Prop :=
  ∃ p q R, C.ChosenPair a b x p q R ∧ Two p ∧ Two q

theorem TwoDemands.flip (A : C.TwoDemands a b x) : C.TwoDemands b a x := by
  obtain ⟨_,_,_,A,hp,hq⟩ := A
  exact ⟨_,_,_,A.flip,hq,hp⟩

include h in
theorem MarkPair.two (A : C.MarkPair a b x) (hs : {tri a b x} ∈ F) :
    C.TwoDemands a b x := by
  have first {a b x : V} (hs : {tri a b x} ∈ F) (hb : ∃ u, C.HasBasicTip a x u)
      (hm : ∃ i, C.MarkedReserve s(a,x) i) (hq : Two (C.HasBasicTip b x)) :
      C.TwoDemands a b x := by
    obtain ⟨i,hi⟩ := hm
    obtain ⟨w,r,hr,hw⟩ := hi.tip
    have A : C.FirstMark a b x r := ⟨hr,⟨w,hw⟩,hb,hq⟩
    obtain ⟨_,B,hp⟩ := A.choose h hs
    exact ⟨_,_,_,B,hp,hq⟩
  rcases A with ⟨ha,hm,hq⟩|⟨hb,hm,hp⟩
  · exact first hs ha hm hq
  · exact (first (by rw [tri_swap]; exact hs) hb hm hp).flip

theorem Enlargeable.two (A : C.Enlargeable a b x) : C.TwoDemands a b x :=
  ⟨_,_,_,.basic (.ordinary A.left A.right),A.left,A.right⟩

include h in
theorem OrdinaryPair.choose (A : C.OrdinaryPair a b x) (hs : {tri a b x} ∈ F) :
    ∃ p q R, C.ChosenPair a b x p q R := by
  rcases A with A|A
  · exact ⟨_,_,_,.basic (A.lists h hs).1⟩
  · obtain ⟨_,_,_,K,_⟩ := A.two h hs
    exact ⟨_,_,_,K⟩

end Tuza.ColorPlan
