import Tuza.NoGrowth
import Tuza.RegularKeys

/-! # Which edges can be omitted

Only lower bounds on the numbers of available witnesses are used here.
In particular, the statements apply without the extra price conditions
on medium singles, the upper bounds at reserve strong singles, or the
restrictions on which short edge can be chosen at a fan.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S : Finset (Sym2 V)}
    {e f g a b c l k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)

/-- The three kinds of strong single, enlarged by dropping conditions
unnecessary for the exclusion of contacts. The order of e and f matters. -/
def UnusedLists (e f g : Sym2 V) : Prop :=
  (Two (C.BasicKey e) ∧ Two (C.PlainKey f)) ∨
  (Two (C.BasicKey e) ∧ (∃ b, C.BasicKey f b) ∧ Two (C.BaseKey f) ∧
    ¬ ∃ c, C.BasicKey g c) ∨
  (Three (C.BasicKey e) ∧ Two (C.PlainKey f))

/-- Each unused edge or short fan edge is eligible. -/
def Eligible (g : Sym2 V) : Prop :=
  ∃ S : Finset (Sym2 V), {S} ∈ F ∧ g ∈ S ∧ ∃ e ∈ S, ∃ f ∈ S,
    e ≠ f ∧ e ≠ g ∧ f ≠ g ∧ (C.UnusedLists e f g ∨
      (Three (C.BasicKey e) ∧ ∃ b, C.BasicKey f b ∧ C.BasicKey g b))

include h hinj hs he hf hg hef heg hfg in
theorem unused (hu : C.UnusedLists e f g) : ¬∃ c, C.AnyKey g c := by
  rintro ⟨c,hc⟩
  rcases hu with ⟨ha,hb⟩|⟨ha,⟨b,hb⟩,hl,hn⟩|⟨ha,hb⟩
  · exact C.ordinary_unused h hs he hf hg hef heg hfg ha hb hc
  · exact C.medium_unused h hinj hs he hf hg hef heg hfg ha hb hl hn hc
  · exact C.reserve_unused h hs he hf hg hef heg hfg ha hb hc

include h hinj in
theorem eligible_basic (hu : C.Eligible g) (hc : C.AnyKey g c) :
    C.BasicKey g c ∧ ¬ C.BaseKey g c := by
  obtain ⟨S,hs,hg,e,he,f,hf,hef,heg,hfg,hu⟩ := hu
  rcases hu with hu|⟨ha,b,hb,hb'⟩
  · exact False.elim (C.unused h hinj hs he hf hg hef heg hfg hu ⟨c,hc⟩)
  · exact (C.fan_short h hs he hf hg hef heg hfg ha hb hb' hc).2

include h in
theorem eligible_nonbase (hu : C.Eligible g) : g ∈ occupied (F \ C.B) \ bases (F \ C.B) := by
  obtain ⟨S,hs,hg,_⟩ := hu
  have hs' := C.single_ordinary hs
  refine mem_sdiff.mpr ⟨IsFeasible.single_sub hs' hg,?_⟩
  intro hm
  obtain ⟨b,hb,hgb⟩ := mem_biUnion.mp hm
  obtain ⟨hb,hc⟩ := mem_filter.mp hb
  have hne : b ≠ {S} := by rintro rfl; simp at hc
  exact disjoint_left.mp (h.feasible.disjoint (mem_sdiff.mp hb).1 hs hne)
    (fixed_subset b hgb) (by simpa using hg)

include h hinj in
/-- Lemma 5.1, the cases with a block edge and an ordinary nonbase
edge. The ordinary edge can be another omitted edge or any spoke. -/
theorem omitted_nonbase_block {i : PageGroup (Sym2 V)} (hu : C.Eligible g)
    (hf : f ∈ occupied (F \ C.B) \ bases (F \ C.B))
    (hi : i ∈ C.B) (he : e ∈ insert (C.extra i) (support i))
    (ht : {g,f,e} ∈ triangles G) : False := by
  have hl : C.LooseKey g (C.extra i) := ⟨f,hf,e,.inr ⟨i,hi,rfl,he⟩,ht⟩
  have hb := (C.eligible_basic h hinj hu (.inl hl)).1
  exact hb.1 (C.block_subset_extended hi (mem_insert_self _ _))

include h hinj in
theorem omitted_pair_block {i : PageGroup (Sym2 V)} (hu : C.Eligible g)
    (hv : C.Eligible f) (hi : i ∈ C.B) (he : e ∈ insert (C.extra i) (support i))
    (ht : {g,f,e} ∈ triangles G) : False :=
  C.omitted_nonbase_block h hinj hu (C.eligible_nonbase h hv) hi he ht

end Tuza.ColorPlan
