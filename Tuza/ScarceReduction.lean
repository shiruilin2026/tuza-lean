import Tuza.ScarceFew

/-! # Classification of the weak singles of §20 by actual contact lists -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


/-- The outcome is oriented so that if only one empty basic list has
options it is the middle demand g. -/
inductive ScarceCase (C : ColorPlan G F) (S : Finset (Sym2 V))
    (f g m : Sym2 V) : Prop
  | zero (hf : C.basicTriangles f = ∅)
      (shape : (C.exteriorOptions g = ∅ ∧ C.exteriorOptions m = ∅) ∨
        (C.exteriorOptions f = ∅ ∧
          (C.exteriorOptions g).card + (C.exteriorOptions m).card ≤ 4))
  | X (k l : Sym2 V) (A : C.SplitBases S f g m k l)
  | bare (A : C.Aligned S f g m) (hg : C.exteriorOptions g = ∅)
      (hm : C.exteriorOptions m = ∅)
  | short (A : C.Aligned S f g m) (hg : (C.exteriorOptions g).card = 1)
      (hm : C.exteriorOptions m = ∅)
      (hl : (C.basicTriangles f).card + (C.exteriorOptions f).card ≤ 4)
  | few (A : C.Aligned S f g m) (hg : (C.exteriorOptions g).card = 1)
      (hm : C.fullTriangles m = ∅) (H : C.FewMarks g)
  | BC (A : C.Aligned S f g m) (hg : 2 ≤ (C.exteriorOptions g).card)
      (hm : C.fullTriangles m = ∅) (H : C.PriorityBC S f)
  | L (r : Sym2 V) (A : C.Aligned S f g m) (hg : (C.exteriorOptions g).card = 1)
      (hm : C.fullTriangles m = ∅) (H : C.PriorityL S f g r)
  | P (r : Sym2 V) (A : C.Aligned S f g m) (hg : C.exteriorOptions g = {r})
      (hm : C.exteriorOptions m = {r}) (H : C.PriorityP S f)
      (hg' : C.fullTriangles g = C.exteriorBases g)
      (hm' : C.fullTriangles m = C.exteriorBases m)

namespace Aligned
variable (A : C.Aligned S f g m)
include A h hi

theorem active_side (hn : ¬C.UnusedChoice m) (B : C.BasicKey f p)
    (H : C.ExteriorOption g k) : C.ScarceCase S f g m := by
  have hc := mem_exteriorOptions.mpr H
  by_cases hx : (C.exteriorOptions m).Nonempty
  · obtain ⟨l,hl⟩ := hx
    have J := mem_exteriorOptions.mp hl
    obtain rfl := A.same H.2 J.2
    exact .P _ A (A.one H J) (A.swap.one J H)
      ⟨A.blank,g,A.second,m,A.last,A.fg.symm,A.fm.symm,A.gm,k,H,J⟩
      (A.full_one h B H J) (A.swap.full_one h B J H)
  have hm := not_nonempty_iff_eq_empty.mp hx
  have he := card_exteriorOptions (C := C) A.single A.second
  by_cases ht : 2 ≤ (C.exteriorOptions g).card
  · have hh : Two (C.ExteriorOption g) := by
      simpa only [Two,one_lt_card_iff,mem_exteriorOptions] using
        (show 1 < (C.exteriorOptions g).card from ht)
    exact .BC A ht (A.empty_last h H hm (.inr ⟨hh,p,B⟩))
      ⟨A.blank,g,A.second,A.fg.symm,hh⟩
  have hl : (C.exteriorOptions g).card = 1 := by
    have := card_pos.mpr (show (C.exteriorOptions g).Nonempty from ⟨_,hc⟩)
    omega
  by_cases hd : 3 ≤ (C.basicTriangles f).card
  case neg =>
    exact .short A hl hm (by have := A.toScarce.few_options h hi H.2; omega)
  have h₀ := A.empty_last h H hm (.inl (C.two_basic A.single A.first (by omega)))
  by_cases hb : 3 ≤ (C.baseTriangles g).card
  · obtain ⟨r,L⟩ := PriorityL.of_counts h A.single A.second A.blank A.fg.symm
      (he ▸ hl) hb
    exact .L r A hl h₀ L
  exact .few A hl h₀ (A.toScarce.few_marks h hn hd (he ▸ hl) (by omega))

end Aligned

namespace Scarce
variable (A : C.Scarce S f g m)
include A h hi

theorem positive (hw : C.Weak S) (B : C.BasicKey f p) :
    C.ScarceCase S f g m ∨ C.ScarceCase S f m g := by
  rcases A.alternatives with ⟨k,l,X⟩|D
  · exact .inl (.X k l X)
  by_cases hg : (C.exteriorOptions g).Nonempty
  · obtain ⟨k,hk⟩ := hg
    exact .inl (D.active_side h hi (hw.2.1 _ A.last) B (mem_exteriorOptions.mp hk))
  by_cases hm : (C.exteriorOptions m).Nonempty
  · obtain ⟨k,hk⟩ := hm
    exact .inr (D.swap.active_side h hi (hw.2.1 _ A.second) B (mem_exteriorOptions.mp hk))
  exact .inl (.bare D (not_nonempty_iff_eq_empty.mp hg) (not_nonempty_iff_eq_empty.mp hm))

theorem classify (hw : C.Weak S) :
    ∃ x y z, C.Scarce S x y z ∧ C.ScarceCase S x y z := by
  by_cases hl : 1 ≤ C.basicSize f
  · obtain ⟨_,B⟩ := basicKey_positive hl
    exact (A.positive h hi hw B).elim (fun H => ⟨_,_,_,A,H⟩) (fun H => ⟨_,_,_,A.swap,H⟩)
  have hf : C.basicTriangles f = ∅ := card_eq_zero.mp (by unfold basicSize at hl; omega)
  have D := Scarce.of_sizes A.single A.second A.first A.last A.fg.symm A.gm A.fm hf A.swap.empty
    h.feasible
  have Q := Scarce.of_sizes A.single A.last A.first A.second A.fm.symm A.gm.symm A.fg hf A.empty
    h.feasible
  by_cases hg : (C.exteriorOptions g).Nonempty
  · by_cases hm : (C.exteriorOptions m).Nonempty
    · exact ⟨_,_,_,A,.zero hf (.inr (A.total_four h hi hg hm))⟩
    by_cases hb : (C.exteriorOptions f).Nonempty
    · exact ⟨_,_,_,Q,.zero A.swap.empty (.inr (Q.total_four h hi hb hg))⟩
    exact ⟨_,_,_,D,.zero A.empty
      (.inl ⟨not_nonempty_iff_eq_empty.mp hb,not_nonempty_iff_eq_empty.mp hm⟩)⟩
  by_cases hm : (C.exteriorOptions m).Nonempty
  · by_cases hb : (C.exteriorOptions f).Nonempty
    · exact ⟨_,_,_,D,.zero A.empty (.inr (D.total_four h hi hb hm))⟩
    exact ⟨_,_,_,Q,.zero A.swap.empty
      (.inl ⟨not_nonempty_iff_eq_empty.mp hb,not_nonempty_iff_eq_empty.mp hg⟩)⟩
  exact ⟨_,_,_,A,.zero hf
    (.inl ⟨not_nonempty_iff_eq_empty.mp hg,not_nonempty_iff_eq_empty.mp hm⟩)⟩

end Scarce

include h hi in
theorem OrderedLists.scarce_cases {x y z : V} (D : C.OrderedLists x y z)
    (hl : C.basicSize s(x,y) = 0) :
    ∃ f g m, C.Scarce (tri x y z) f g m ∧ C.ScarceCase (tri x y z) f g m :=
  (D.scarce h hl).classify h hi D.weak


end
end Tuza.ColorPlan

