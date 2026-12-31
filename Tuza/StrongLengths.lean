import Tuza.FullLengths
import Tuza.OmissionSelection
import Tuza.Latent

/-! # The length tests defining the strong singles in §4.3

The omitted edge is ab. The demands are ax and bx, with ax the short
one whenever a short demand is specified. Counts are of contact triangles.
For comparisons between the two basic lists we retain the tips themselves.
-/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {a b x u : V} {e : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hs : {tri a b x} ∈ F)

/-- The two exceptions when both basic lengths are exactly two. -/
def PassesExceptions (C : ColorPlan G F) (a b x : V) : Prop :=
  (C.basicTriangles s(a, x)).card = 2 → (C.basicTriangles s(b, x)).card = 2 →
  (¬ ∃ i, C.MarkedReserve s(a, x) i) → (¬ ∃ i, C.MarkedReserve s(b, x) i) →
    ((C.baseTriangles s(a, x)).Nonempty ∨ (C.baseTriangles s(b, x)).Nonempty) ∧
    (C.basicTips a x = C.basicTips b x →
      (C.baseTriangles s(a, x)).Nonempty ∧ (C.baseTriangles s(b, x)).Nonempty)

/-- Emptiness on ab follows from these two demand tests. -/
def OrdinaryLengths (C : ColorPlan G F) (a b x : V) : Prop :=
  2 ≤ (C.basicTriangles s(b, x)).card ∧
    ((2 ≤ (C.basicTriangles s(a, x)).card ∧ C.PassesExceptions a b x) ∨
     ((C.basicTriangles s(a, x)).card = 1 ∧ ∃ i, C.MarkedReserve s(a, x) i))

structure MediumLengths (C : ColorPlan G F) (a b x : V) : Prop where
  unused : C.basicTriangles s(a, b) = ∅
  short : (C.basicTriangles s(a, x)).card = 1
  long : 2 ≤ (C.basicTriangles s(b, x)).card
  noMark : ¬ ∃ i, C.MarkedReserve s(a, x) i
  bases : 2 ≤ (C.baseTriangles s(a, x)).card
  whenTwo : (C.basicTriangles s(b, x)).card = 2 →
    3 ≤ (C.baseTriangles s(a, x)).card ∧
    ((C.basicTips a x ∪ C.basicTips b x).card = 2 → 4 ≤ (C.fullTriangles s(b, x)).card)

/-- Full base contacts having an exterior red edge. -/
noncomputable def exteriorBases (C : ColorPlan G F) (e : Sym2 V) : Finset (Finset (Sym2 V)) := by
  classical
  exact (C.baseTriangles e).filter fun T => ∃ r ∈ T, r ∉ extended G F

/-- The two base bounds retain the extra restrictions used for pricing.
The local omission argument itself needs only the two inputless marks. -/
structure ReserveLengths (C : ColorPlan G F) (a b x : V) : Prop where
  unused : C.basicTriangles s(a, b) = ∅
  empty : C.basicTriangles s(a, x) = ∅
  long : 3 ≤ (C.basicTriangles s(b, x)).card
  exterior : (C.exteriorBases s(a, x)).card = 1
  total : (C.baseTriangles s(a, x)).card ≤ 2
  blocks : Two (fun i => C.MarkedReserve s(a, x) i ∧ C.InputlessBlock i)

def StrongLengths (C : ColorPlan G F) (a b x : V) : Prop :=
  C.OrdinaryLengths a b x ∨ C.MediumLengths a b x ∨ C.ReserveLengths a b x

theorem base_triangles_nonempty (ht : (C.baseTriangles e).Nonempty) :
    ∃ k, C.BaseKey e k := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨ht,g,d,r,hg,hr,rfl⟩ := C.mem_baseTriangles.mp hT
  obtain ⟨k,hk⟩ := C.tag_of_red hr
  exact ⟨k,g,d,r,hg,hk,hr,ht⟩

theorem OrdinaryLengths.pair (L : C.OrdinaryLengths a b x) : C.OrdinaryPair a b x := by
  obtain ⟨hb,ha⟩ := L
  have hq := C.basic_tips_two hb
  rcases ha with ⟨ha,hex⟩|⟨ha,hm⟩
  · have hp := C.basic_tips_two ha
    by_cases h₁ : 3 ≤ (C.basicTriangles s(a, x)).card
    · exact .inl (.inl (.ordinary hp hq (.inl (C.basic_tips_three h₁))))
    by_cases h₂ : 3 ≤ (C.basicTriangles s(b, x)).card
    · exact .inl (.inl (.ordinary hp hq (.inr (C.basic_tips_three h₂))))
    refine .inl (.inr ⟨hp,hq,?_⟩)
    by_cases hm : ∃ i, C.MarkedReserve s(a, x) i
    · exact .inl hm
    by_cases hn : ∃ i, C.MarkedReserve s(b, x) i
    · exact .inr (.inl hn)
    obtain ⟨hs,he⟩ := hex (by omega) (by omega) hm hn
    refine .inr (.inr ⟨hs.imp base_triangles_nonempty base_triangles_nonempty,?_⟩)
    intro hh
    have heq : C.basicTips a x = C.basicTips b x := by
      ext t
      simpa only [mem_basicTips] using hh t
    exact (he heq).imp base_triangles_nonempty base_triangles_nonempty
  obtain ⟨u,hu⟩ := C.basic_tips_fixed ha
  exact .inr (.inl ⟨⟨u,(hu u).mpr rfl⟩,hm,hq⟩)

include h hinj hs in
theorem MediumLengths.first (L : C.MediumLengths a b x) : C.MediumFirst a b x := by
  have ha := tip_edge a b x
  have hb : s(b, x) ∈ tri a b x := by simp [tri]
  have hd := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hne : s(a, x) ≠ s(b, x) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  obtain ⟨u,hu⟩ := C.basic_tips_fixed L.short
  have hl := L.long
  refine ⟨⟨u,hu⟩,C.basic_tips_two hl,C.two_base h hs ha L.bases,?_ ,?_⟩
  · by_cases h₃ : 3 ≤ (C.basicTriangles s(b, x)).card
    · exact .inl (C.basic_tips_three h₃)
    exact .inr ((C.three_base_iff h hs ha).mpr (L.whenTwo (by omega)).1)
  · intro v hv hv'
    by_cases h₃ : 3 ≤ (C.basicTriangles s(b, x)).card
    · exact .inl (C.basic_tips_three h₃)
    have hb₂ : (C.basicTriangles s(b, x)).card = 2 := by omega
    obtain ⟨hk,hfull⟩ := L.whenTwo hb₂
    have hsub : C.basicTips a x ⊆ C.basicTips b x := by
      intro t ht
      have heq := ((hu t).mp (C.mem_basicTips.mp ht)).trans ((hu v).mp hv).symm
      exact heq.symm ▸ C.mem_basicTips.mpr hv'
    refine .inr (C.medium_marked_tips h hinj hs ha hb hne
      ((C.three_base_iff h hs ha).mpr hk) hb₂ (hfull ?_))
    rw [union_eq_right.mpr hsub,C.card_basicTips,hb₂]

theorem ReserveLengths.data (L : C.ReserveLengths a b x) : C.ReserveData a b x := by
  refine ⟨?_,C.basic_tips_three L.long,L.blocks⟩
  rintro ⟨u,hu⟩
  have hm := C.basic_tip_triangle.mp (C.mem_basicTips.mpr hu)
  rw [L.empty] at hm
  exact notMem_empty _ hm

theorem StrongLengths.bounds (L : C.StrongLengths a b x) :
    C.StrongBounds s(b, x) s(a, x) s(a, b) := by
  rcases L with ⟨hb,⟨ha,_⟩|⟨ha,hm⟩⟩|L|L
  · exact .inl ⟨hb,ha⟩
  · exact .inr (.inl ⟨hb,card_pos.mp (by omega),hm⟩)
  · exact .inr (.inr (.inl ⟨L.long,card_pos.mp (by rw [L.short]; omega),L.bases,L.unused⟩))
  · obtain ⟨i,j,hi,hj,hne⟩ := L.blocks
    exact .inr (.inr (.inr ⟨L.long,i,j,hi.1,hj.1,hne⟩))

include h hinj hs in
theorem StrongLengths.pair (L : C.StrongLengths a b x) : C.AllPair a b x := by
  rcases L with L|L|L
  · exact .inl L.pair
  · exact .inr (.inr (.inr (.inl (L.first h hinj hs))))
  · exact .inr (.inl L.data)

include h hinj hs in
theorem StrongLengths.unused_edge (L : C.StrongLengths a b x) :
    C.Eligible s(a, b) ∧ ¬ ∃ k, C.AnyKey s(a, b) k := by
  have h₁ : s(b, x) ∈ tri a b x := by simp [tri]
  have h₂ := tip_edge a b x
  have h₃ : s(a, b) ∈ tri a b x := by simp [tri]
  have hd := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hef : s(b, x) ≠ s(a, x) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have heg : s(b, x) ≠ s(a, b) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hfg : s(a, x) ≠ s(a, b) := by simp only [ne_eq,Sym2.eq_iff]; grind only
  have hl := C.strong_lists h hs h₁ h₂ L.bounds
  exact ⟨⟨_,hs,h₃,_,h₁,_,h₂,hef,heg,hfg,.inl hl⟩,
    C.unused h hinj hs h₁ h₂ h₃ hef heg hfg hl⟩

end Tuza.ColorPlan
