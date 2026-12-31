import Tuza.OptionClash
import Tuza.JoinedGeometry

/-! # Two retained options against a fixed exterior option (§9.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q r' d' a' : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

/-- If the fixed input conflicts with a second input, every mark
can be avoided with the fixed input. Its only opposite in that block
would be the second input, which cannot be red. -/
theorem Clashes.input_ok (B : C.Clashes d e) (hf : IsFeasible (triangles G) F)
    (hc : C.Calls f e) (hr : C.Red r) : C.InputOK d r := by
  intro i hi hdi hri ha
  rcases B with ⟨j,hj,hdj,_⟩|⟨j,hj,hdj,hej,hde⟩
  · obtain ⟨hj,hjn⟩ := mem_sdiff.mp (mem_filter.mp hj).1
    have heq := zone_owner hf (mem_filter.mp (C.sub hi)).1 hj hdi (zone_mem_of_support hdj)
    exact hjn (heq ▸ hi)
  obtain rfl := zone_owner hf (mem_filter.mp (C.sub hi)).1 (mem_filter.mp (C.sub hj)).1 hdi hdj
  exact hc.cannot_be_red (unique_opposite hf (C.sub hi) hdi hri hej ha hde ▸ hr)

/-- Two distinct marks cannot both be the forbidden opposite of
a fixed input. -/
theorem input_ok_or (hf : IsFeasible (triangles G) F)
    (hne : r ≠ s) : C.InputOK d r ∨ C.InputOK d s := by
  by_contra! hn
  unfold InputOK at hn
  push Not at hn
  obtain ⟨⟨i,hi,hdi,hri,ha⟩,j,hj,hdj,hsj,hb⟩ := hn
  obtain rfl := zone_owner hf (mem_filter.mp (C.sub hi)).1 (mem_filter.mp (C.sub hj)).1 hdi hdj
  exact hne (unique_opposite hf (C.sub hi) hdi hri hsj ha hb)

/-- The conditions in this predicate are precisely the disjointness
tests left over after the two priority singles have been fixed. -/
structure Retained (t b s a r : Sym2 V) : Prop where
  join : r ≠ t
  fixed : r ≠ s
  base : a ≠ b

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J h hinj

theorem retained_clash (A : C.SideBase S f e a d r) (B : C.SideBase T g k b l s)
    (hs : s ∉ extended G F) (hst : s ≠ t)
    (ha : Retained t b s a r) (hok : C.InputOK l r) : C.Clashes l d := by
  have M := J.requests h A.contact B.contact hs ha.join hst ha.fixed ha.base
  exact (M.two_options h hinj A.call B.call (A.separate h J.left) hok ha.base).flip

/-- A fixed exterior option cannot coexist with two retained choices
whose inputs are apart. The two choices may share their exterior red. -/
theorem no_two_retained (A : C.SideBase S f e a d r) (A' : C.SideBase S f m a' d' r')
    (B : C.SideBase T g k b l s) (hs : s ∉ extended G F) (hst : s ≠ t)
    (ha : Retained t b s a r) (ha' : Retained t b s a' r')
    (hd : Apart d d') (hr : r ≠ r' ∨ r ∉ extended G F) : False := by
  have hk : C.InputOK l r ∨ C.InputOK l r' := by
    rcases hr with hr|hr
    · exact input_ok_or h.feasible hr
    exact .inl (.outside hr)
  have aux : C.Clashes l d ∧ C.Clashes l d' := by
    rcases hk with hk|hk
    · have hc := J.retained_clash h hinj A B hs hst ha hk
      exact ⟨hc,J.retained_clash h hinj A' B hs hst ha' (hc.input_ok h.feasible A.call A'.red)⟩
    have hc := J.retained_clash h hinj A' B hs hst ha' hk
    exact ⟨J.retained_clash h hinj A B hs hst ha (hc.input_ok h.feasible A'.call A.red),hc⟩
  exact Clashes.meet h.feasible (C.calls_free h.feasible B.call) aux.1 aux.2 hd

omit hinj in
theorem no_two_at_spoke (A : C.SideBase S f e a d r) (A' : C.SideBase S f m a' d' r')
    (B : C.Giant T g k n b s j) (hst : s ≠ t)
    (ha : Retained t b s a r) (ha' : Retained t b s a' r')
    (hd : Apart d d') (hn : d ≠ b) (hn' : d' ≠ b) : False := by
  have hc := (J.base_against_spoke h A B ha.join hst ha.fixed).resolve_left hn
  have hc' := (J.base_against_spoke h A' B ha'.join hst ha'.fixed).resolve_left hn'
  exact Clashes.meet h.feasible B.off (.inl hc.flip) (.inl hc'.flip) hd

end PriorityJoin
end Tuza.ColorPlan
