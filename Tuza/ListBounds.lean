import Tuza.Growth

/-! # List bounds for the three sorts of strong single

For each type we use only the lower bounds needed in the no-growth
argument. In particular the extra conditions for the later accounting
are unnecessary for these conclusions.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S : Finset (Sym2 V)}
    {e f g a b c l k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)

def StrongBounds (e f g : Sym2 V) : Prop :=
  (2 ≤ (C.basicTriangles e).card ∧ 2 ≤ (C.basicTriangles f).card) ∨
  (2 ≤ (C.basicTriangles e).card ∧ (C.basicTriangles f).Nonempty ∧
    ∃ i, C.MarkedReserve f i) ∨
  (2 ≤ (C.basicTriangles e).card ∧ (C.basicTriangles f).Nonempty ∧
    2 ≤ (C.baseTriangles f).card ∧ C.basicTriangles g = ∅) ∨
  (3 ≤ (C.basicTriangles e).card ∧ ∃ i j, C.MarkedReserve f i ∧
    C.MarkedReserve f j ∧ i ≠ j)

private theorem basic_of_nonempty (ha : (C.basicTriangles f).Nonempty) :
    ∃ b, C.BasicKey f b := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨ht,w,hw,b,hb,rfl⟩ := C.mem_basicTriangles.mp ht
  exact ⟨b,hb,w,hw,ht⟩

include h hs he hf in
theorem strong_lists (hu : C.StrongBounds e f g) : C.UnusedLists e f g := by
  rcases hu with ⟨ha,hb⟩|⟨ha,hb,i,hi⟩|⟨ha,hb,hl,hn⟩|⟨ha,i,j,hi,hj,hij⟩
  · obtain ⟨a,b,ha',hb',hab⟩ := C.two_basic hs hf hb
    exact .inl ⟨C.two_basic hs he ha,a,b,ha'.plain,hb'.plain,hab⟩
  · obtain ⟨b,hb⟩ := C.basic_of_nonempty hb
    have hne : b ≠ C.extra i := fun heq =>
      hb.1 (heq.symm ▸ C.block_subset_extended hi.1 (mem_insert_self _ _))
    exact .inl ⟨C.two_basic hs he ha,b,C.extra i,hb.plain,C.marked_key hi,hne⟩
  · refine .inr (.inl ⟨C.two_basic hs he ha,C.basic_of_nonempty hb,C.two_base h hs hf hl,?_⟩)
    rintro ⟨c,hc,w,hw,ht⟩
    have hm := C.mem_basicTriangles.mpr ⟨ht,w,hw,c,hc,rfl⟩
    rw [hn] at hm
    exact notMem_empty _ hm
  · have hne : C.extra i ≠ C.extra j := fun heq => hij (C.injective hi.1 hj.1 heq)
    exact .inr (.inr ⟨C.three_basic hs he ha,C.extra i,C.extra j,C.marked_key hi,
      C.marked_key hj,hne⟩)

include h hinj hs he hf hg hef heg hfg in
/-- The unused edge has no full contact or reserve, and is eligible
for the block exclusions. -/
theorem strong_exclusion (hu : C.StrongBounds e f g) :
    C.Eligible g ∧ (¬∃ T c, C.Incidence S T g c) ∧ ¬∃ i, C.Reserve g i := by
  have hl := C.strong_lists h hs he hf hu
  exact ⟨⟨_,hs,hg,e,he,f,hf,hef,heg,hfg,.inl hl⟩,
    C.unused_exclusion h hinj hs he hf hg hef heg hfg hl⟩

include h hinj in
/-- The two short edges have neither an additional contact nor a reserve. -/
theorem fan_exclusion {x y z u : V} (hs : {tri z x y} ∈ F)
    (hx : C.HasBasicTip z x u) (hy : C.HasBasicTip z y u)
    (hlong : Three (C.HasBasicTip x y)) :
    ∀ g ∈ ({s(z,x),s(z,y)} : Finset (Sym2 V)),
      C.Eligible g ∧ (∀ T c, C.Incidence (tri z x y) T g c → T ∈ C.basicTriangles g) ∧
        ¬∃ i, C.Reserve g i := by
  obtain ⟨hl,hr⟩ := C.fan_eligible h hs hx hy hlong
  intro g hg
  have hu : C.Eligible g := by
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact hl
    · exact hr
  exact ⟨hu,fun _ _ ht => C.eligible_no_addition h hinj hu ht,C.eligible_no_reserve h hinj hu⟩

end Tuza.ColorPlan
