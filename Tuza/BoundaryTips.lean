import Tuza.ReserveAvoid

/-! # Boundary choices for a pair of successive demands

A boundary choice includes a legal completion on its companion.
An ordinary pair has a basic boundary choice, and either two
completable choices or a prescribed fan tip.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}

def OpenOption (C : ColorPlan G F) (a x u : V) : Prop := ∃ r, C.OpenTip a x u r

def Boundary (C : ColorPlan G F) (a b x u : V) (r : Sym2 V) : Prop :=
  C.OpenTip a x u r ∧ ∃ v s, C.OpenTip b x v s ∧ u ≠ v ∧ C.Separate r s

def Reach (C : ColorPlan G F) (a b x u : V) : Prop := ∃ r, C.Boundary a b x u r

theorem HasBasicTip.option (w : C.HasBasicTip a x u) : C.OpenOption a x u := by
  obtain ⟨_,w⟩ := w
  exact ⟨_,w.openTip⟩

theorem BasicTipKey.boundary (w : C.BasicTipKey a x u r)
    (hw : C.OpenOption b x v) (hne : u ≠ v) : C.Boundary a b x u r := by
  obtain ⟨s,hs⟩ := hw
  exact ⟨w.openTip,v,s,hs,hne,.of_out w.2.1⟩

theorem OpenTip.complete (w : C.OpenTip a x u r) (hl : Two (C.HasBasicTip b x)) :
    C.Boundary a b x u r := by
  obtain ⟨v,⟨s,hs⟩,hv⟩ := hl.avoid u
  exact ⟨w,v,s,hs.openTip,hv.symm,(Separate.of_out hs.2.1).flip⟩

theorem Two.options (hp : Two (C.HasBasicTip a x)) : Two (C.OpenOption a x) := by
  obtain ⟨u,v,hu,hv,hn⟩ := hp
  exact ⟨u,v,hu.option,hv.option,hn⟩

omit [DecidableEq V] [Fintype V] in
theorem Three.first_two (hp : Three p) : Two p := by
  obtain ⟨u,v,_,hu,hv,_,hn,_⟩ := hp
  exact ⟨u,v,hu,hv,hn⟩

omit [DecidableEq V] [Fintype V] in
theorem Three.two_avoiding (hp : Three p) (t : V) : Two fun u => p u ∧ u ≠ t := by
  obtain ⟨u,hu,ht,_⟩ := hp.avoid t t
  obtain ⟨v,hv,ht',hn⟩ := hp.avoid t u
  exact ⟨u,v,⟨hu,ht⟩,⟨hv,ht'⟩,hn.symm⟩

theorem Two.boundary (hp : Two (C.HasBasicTip a x)) (hq : Two (C.OpenOption b x)) :
    Two (C.Reach a b x) := by
  obtain ⟨u,v,⟨r,hu⟩,⟨s,hv⟩,hn⟩ := hp
  obtain ⟨_,ht,ht'⟩ := hq.avoid u
  obtain ⟨_,hw,hw'⟩ := hq.avoid v
  exact ⟨u,v,⟨r,hu.boundary ht ht'.symm⟩,⟨s,hv.boundary hw hw'.symm⟩,hn⟩

theorem Two.reach (hp : Two (C.OpenOption a x)) (hq : Two (C.HasBasicTip b x)) :
    Two (C.Reach a b x) := by
  obtain ⟨u,v,⟨r,hu⟩,⟨s,hv⟩,hn⟩ := hp
  exact ⟨u,v,⟨r,hu.complete hq⟩,⟨s,hv.complete hq⟩,hn⟩

include h in
theorem add_mark {i} (hs : {tri a b x} ∈ F) (hb : ∃ u, C.HasBasicTip a x u)
    (hm : C.MarkedReserve s(a,x) i) : Two (C.OpenOption a x) := by
  obtain ⟨u,hu⟩ := hb
  obtain ⟨v,hv⟩ := hm.tip
  have hn : u ≠ v := fun heq =>
    hv.not_basic h hs (tip_edge _ _ _) (tip_edge _ _ _) (heq ▸ hu)
  obtain ⟨r,_,hr⟩ := hv
  exact ⟨u,v,hu.option,⟨r,hr⟩,hn⟩

theorem ReservedFirst.open_two (A : C.ReservedFirst a b x) (hf : IsFeasible (triangles G) F) :
    Two (C.OpenOption a x) := by
  obtain ⟨u,v,r,s,hu,hv,hn,_⟩ := A.options hf
  exact ⟨u,v,⟨r,hu⟩,⟨s,hv⟩,hn⟩

end Tuza.ColorPlan
