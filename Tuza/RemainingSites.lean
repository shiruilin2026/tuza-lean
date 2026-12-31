import Tuza.FanPartition
import Tuza.OrdinaryEstimate

/-! # Locating every single still requiring a payment (§22) -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


def unsettled := X.further.filter fun i => X.entry i ∉ C.specialSingles ∧ i ∉ X.latentSites

def needsWork := X.unsettled.filter fun i => 86 < X.choicePrice i

def shortfall := ∑ i ∈ X.needsWork, (X.choicePrice i - 86)

def EligibleFan (i : Fin (singleCount F)) : Prop :=
  ∃ a x y u, X.entry i = tri a x y ∧ C.UniqueFan a x y u

theorem fan_at (hu : i ∈ X.unsettled) (W : C.FanWitness (X.entry i) e r) :
    X.EligibleFan i := by
  obtain ⟨hf,hsp,hla⟩ := mem_filter.mp hu
  obtain ⟨ho,hm⟩ := mem_sdiff.mp hf
  have hn := (mem_sdiff.mp ho).2
  have hi' := X.in_class.mpr ⟨_,W⟩
  have hc : (X.fanClass r).card ≤ 1 := by
    by_contra! hh
    exact hn (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hh⟩,hi'⟩)
  obtain ⟨hs,a,x,y,u,he,rfl,rfl,A⟩ := W
  refine ⟨a,x,y,u,he,he ▸ hs,A,?_,he ▸ hsp,?_,?_⟩
  · intro c d z v hs' B hr
    obtain ⟨j,hj⟩ := (X.mem _).mp hs'
    have hh : j ∈ X.fanClass s(a,u) := X.in_class.mpr
      ⟨s(d,z),X.entry_single _,_,_,_,_,hj,rfl,hr,B⟩
    rw [← he,← hj,card_le_one.mp hc _ hi' _ hh]
  · rw [← he]
    exact fun g hg H => hla (mem_filter.mpr ⟨ho,g,hg,H⟩)
  rw [← he]
  exact fun P g t H => hm (mem_filter.mpr ⟨ho,g,t,P,H⟩)

theorem weak_or_fan (hu : i ∈ X.unsettled) : C.Weak (X.entry i) ∨ X.EligibleFan i := by
  by_cases hw : ∃ e r, C.FanWitness (X.entry i) e r
  · obtain ⟨_,_,W⟩ := hw
    exact .inr (X.fan_at hu W)
  have h₁ := (mem_sdiff.mp (mem_filter.mp hu).1).1
  have h₂ := (mem_sdiff.mp h₁).1
  have h₃ := (mem_sdiff.mp h₂).2
  exact .inl ⟨X.entry_single _,fun e he hn => h₃ (mem_filter.mpr ⟨mem_univ _,e,he,hn⟩),
    fun e r W => hw ⟨e,r,W⟩⟩

theorem no_basic_solution (hu : i ∈ X.needsWork) :
    ¬ C.Overlapping (X.entry i) ∧
    (C.Designations (X.entry i) → ¬ X.Cooperates X.further i) ∧
    86 < X.directCost i := by
  have hp := (mem_filter.mp hu).2
  obtain ⟨hc,hq⟩ := lt_min_iff.mp hp
  have h₁ := (lt_min_iff.mp hc).2
  unfold patternPrice at hq
  split at hq
  · norm_num at hq
  rename_i hn
  refine ⟨hn,fun hd hA => ?_,by exact_mod_cast h₁⟩
  rw [ite_eq_left (And.intro hd hA)] at hq
  exact lt_irrefl _ hq

include h hi in
theorem remaining_classes (hu : i ∈ X.needsWork) :
    C.WeakCase (X.entry i) ∨
    (∃ a x y u, X.entry i = tri a x y ∧ C.UniqueFan a x y u ∧
      ((∃ P Q, C.SpokeFan a x y u P Q ∧ P ≠ Q) ∨
       (InSingle F s(x,u) ∧ InSingle F s(y,u)))) := by
  rcases X.weak_or_fan (mem_filter.mp hu).1 with W|⟨a,x,y,u,he,D⟩
  · exact .inl (W.partition h hi)
  exact .inr ⟨a,x,y,u,he,D,D.cases_YZ h hi⟩

end
end Tuza.ColorPlan.RegularIndex
