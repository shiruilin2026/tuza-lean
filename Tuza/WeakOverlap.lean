import Tuza.WeakBuy
import Tuza.FanMoveEstimate

/-! # An actual payment at an unchanged 2,2,0 single with an overlap (§14) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


structure OverlapPair (C : ColorPlan G F) (S : Finset (Sym2 V)) (e f r : Sym2 V) : Prop where
  single : {S} ∈ F
  left : e ∈ S
  right : f ∈ S
  diff : e ≠ f
  first : C.BasicKey e r
  second : C.BasicKey f r
  two : C.basicSize e = 2
  two' : C.basicSize f = 2
  fixed : C.StableList S e
  fixed' : C.StableList S f
  only : ∀ ⦃T g k⦄, C.Incidence S T g k → g = e ∨ g = f

def Overlapping (C : ColorPlan G F) (S : Finset (Sym2 V)) : Prop :=
  ∃ e f r, C.OverlapPair S e f r

include h hi in
theorem OrderedLists.overlap (D : C.OrderedLists a x y) (hl : 2 ≤ C.basicSize s(a,x))
    (hf : C.StableList (tri a x y) s(a,x)) (hg : C.StableList (tri a x y) s(x,y))
    (hd : ¬ Disjoint (C.basicTips a x) (C.basicTips y x)) : C.Overlapping (tri a x y) := by
  obtain ⟨u,ha,hy⟩ := not_disjoint_iff.mp hd
  have hs : {tri x a y} ∈ F := by rw [tri_swap]; exact D.single
  have flip {z : V} (H : C.HasBasicTip z x u) : C.HasBasicTip x z u := by
    obtain ⟨k,H⟩ := H
    exact ⟨k,H.openTip.swap.triangle,H.2.1,H.openTip.swap.edge⟩
  obtain ⟨h₁,h₂⟩ := C.fan_basic_keys h hs (flip (C.mem_basicTips.mp ha)) (flip (C.mem_basicTips.mp hy))
  rw [Sym2.eq_swap (a := x) (b := a)] at h₁
  obtain ⟨h₃,h₄,_⟩ := D.big_pair hl
  refine ⟨s(a,x),s(x,y),s(x,u),D.single,by simp [tri],by simp [tri],?_,h₁,h₂,h₃,h₄,hf,hg,?_⟩
  · have ht := tri_distinct ((h.feasible.valid _ D.single).subset (mem_singleton_self _))
    rw [ne_eq,Sym2.eq_iff]
    grind only
  intro T g k I
  have hh := I.2.2.1
  rw [tri,mem_insert,mem_insert,mem_singleton] at hh
  rcases hh with hh|hh|hh
  · exact .inl hh
  · exact .inr hh
  rw [Sym2.eq_swap] at hh
  exact False.elim (D.empty_full h hi hl ⟨T,k,hh ▸ I⟩)

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

include h in
theorem overlapping_pay (H : C.Overlapping (X.entry i)) : X.CanPay {i} (667/8) := by
  obtain ⟨e,f,r,H⟩ := H
  obtain ⟨a,p,k,A⟩ := two_entries H.single H.left H.two H.first
  obtain ⟨d,q,l,B⟩ := two_entries H.single H.right H.two' H.second
  refine ⟨fun _ => commonBuy e a p f d q r,?_,?_⟩
  · intro K b σ c j hj T g m I _ hn
    obtain rfl := mem_singleton.mp hj
    apply A.cover B _ hn
    rcases H.only I with rfl|rfl
    · exact .inl ⟨I.2.2.2.1,H.fixed I⟩
    exact .inr ⟨I.2.2.2.1,H.fixed' I⟩
  have hh : 116 * (𝔼 c, ((commonBuy e a p f d q r c).card : ℝ)) ≤ 667/8 := by
    simpa [Fintype.expect_eq_sum_div_card] using
      (Rat.cast_le (K := ℝ)).mpr (A.price h B H.single H.left H.right H.diff)
  linarith only [hh]

end RegularIndex
end
end Tuza.ColorPlan
