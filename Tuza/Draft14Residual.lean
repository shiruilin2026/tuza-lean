import Tuza.Draft14Family
import Tuza.Draft22Bases
import Tuza.DuoGiverWeak
import Tuza.RemainingSites
import Tuza.LocalParity

/-! # §§14, 22. Locating the boundary of the ordinary family

A dispensable incidence cannot belong to any of the singles handled
by a strong, grouped, reconfigured, special or latent purchase. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (U : Supply F)

include h in
theorem weak_unsettled (A : C.Weak (X.entry i)) : i ∈ X.unsettled := by
  have ns : i ∉ X.strong := by
    intro hs
    obtain ⟨e,he,U⟩ := (mem_filter.mp hs).2
    exact A.2.1 e he U
  have ng : i ∉ X.groupedFans := by
    intro hg
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hg
    obtain ⟨f,H⟩ := X.in_class.mp hr
    exact A.2.2 f r H
  have nm : i ∉ X.moveSites := by
    intro hm
    obtain ⟨e,r,P,M⟩ := (mem_filter.mp hm).2
    obtain ⟨_,_,_,_,_,B⟩ := M.position
    exact A.2.2 _ _ B
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_univ _,ns⟩,ng⟩,nm⟩,?_,?_⟩
  · intro hs
    obtain ⟨P,H⟩ := mem_specialSingles.mp hs
    rcases H with ⟨_,_,a,b,x,he,_,B⟩|⟨_,_,a,b,x,u,he,_,B⟩
    · exact A.2.1 s(a,b) (by rw [he]; simp [tri]) ⟨a,b,x,rfl,he ▸ A.1,B⟩
    exact A.2.2 s(b,x) s(a,u) ⟨A.1,a,b,x,u,he,rfl,rfl,B.lengths⟩
  intro hl
  obtain ⟨e,he,⟨k,L⟩,_⟩ := (mem_filter.mp hl).2
  obtain ⟨f,W⟩ := L.fan h A.1 he
  exact A.2.2 _ _ W

include h hi in
theorem disp_unsettled (I : C.Incidence (X.entry i) T e k)
    (hd : C.Dispensable (X.entry i) T) : i ∈ X.unsettled :=
  weak_unsettled X h (dispense_weak h hi (X.entry_single i) I hd)

def family := X.unsettled.filter fun i => classOf X i
def rest := X.unsettled \ family X

theorem subset : family X ⊆ X.unsettled := filter_subset _ _
theorem unpaid : X.unsettled ⊆ X.further := filter_subset _ _

theorem enough : Sufficient X D (fun i T => splitRule (X.splitSide i) T) := by
  intro i _ _ e _ T _ _ _ _
  rw [split_heads]

theorem retained_budget : 116 * ((X.further \ X.unsettled).card : ℝ) ≤
    ∑ i ∈ X.further \ X.unsettled, X.share22 i := by
  have ha (i) (hi : i ∈ X.further \ X.unsettled) : 116 ≤ X.share22 i := by
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hi
    have hh : ¬ (X.entry i ∉ C.specialSingles ∧ i ∉ X.latentSites) :=
      fun hx => hn (mem_filter.mpr ⟨hf,hx⟩)
    unfold share22 extra22
    split_ifs <;> first | norm_num; done | tauto
  simpa only [sum_const,nsmul_eq_mul,mul_comm (↑_ : ℝ) 116] using
    (sum_le_sum ha)

include h hi in
theorem retained :
    ∃ (Y : C.MarkBuy) (u : C.MarkTally), C.MarkBound Y u 4 (X.further \ X.unsettled).card ∧
      C.tallyWeight u ≤ ∑ i ∈ X.further \ X.unsettled, X.share22 i ∧
      ∀ b σ c, ∀ i ∈ X.further, i ∉ X.unsettled →
        ∀ T e k, C.Incidence (X.entry i) T e k → ¬K.secured b σ c T → ¬Disjoint T (Y b σ c) := by
  obtain ⟨A,u,hA,hu,hp⟩ := X.ordinary_local h hi (X.further \ X.unsettled)
  refine ⟨fun b _ c => A b c,fun b _ c => if b then u c else (A false c).card,
    MarkBound.of_counts (u := fun _ => u) (fun _ => hu),?_,?_⟩
  · simpa only [tallyWeight, Fintype.expect_const,ite_true,Bool.false_eq_true,ite_false]
      using hp.trans (retained_budget X)
  intro b σ c i hf hn T e k I
  exact hA K b σ c i (mem_sdiff.mpr ⟨hf,hn⟩) T e k I
    (fun hd => hn (disp_unsettled X h hi I hd))

/-- The four rows still needed by the proof in §22, in decreasing
order of basic list lengths. The last alternative includes the empty triple. -/
def tailLengths (a x y : V) : Prop :=
  (2 ≤ C.basicSize s(x,y) ∧ C.basicSize s(a,x) = 1 ∧ C.basicSize s(a,y) = 0) ∨
  (C.basicSize s(x,y) = 1 ∧ C.basicSize s(a,x) = 1 ∧ C.basicSize s(a,y) = 1) ∨
  (C.basicSize s(x,y) = 1 ∧ C.basicSize s(a,x) = 1 ∧ C.basicSize s(a,y) = 0) ∨
  (C.basicSize s(a,x) = 0 ∧ C.basicSize s(a,y) = 0)

include h hi in
theorem remaining (hm : i ∈ rest X) :
    (∃ a x y, X.entry i = tri a x y ∧ C.OrderedLists a x y ∧ tailLengths (C := C) a x y) ∨
    (∃ a x y u, X.entry i = tri a x y ∧ C.UniqueFan a x y u ∧
      ((∃ P Q, C.SpokeFan a x y u P Q ∧ P ≠ Q) ∨
        (InSingle F s(x,u) ∧ InSingle F s(y,u)))) := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hm
  rcases X.weak_or_fan hu with W|⟨a,x,y,u,he,A⟩
  · obtain ⟨a,x,y,he,A⟩ := W.ordered h
    refine .inl ⟨a,x,y,he,A,?_⟩
    have ex (hl : 2 ≤ C.basicSize s(x,y))
        (hw : 2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y)) : False := by
      apply hn
      exact mem_filter.mpr ⟨hu,by rw [classOf,he]; exact A.outer_actual h hi hl hw⟩
    have hp : ¬(2 ≤ C.basicSize s(x,y) ∧ (2 ≤ C.basicSize s(a,x) ∨ 1 ≤ C.basicSize s(a,y))) :=
      fun hc => ex hc.1 hc.2
    have := A.long
    have := A.short
    unfold tailLengths
    omega
  exact .inr ⟨a,x,y,u,he,A,A.cases_YZ h hi⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
