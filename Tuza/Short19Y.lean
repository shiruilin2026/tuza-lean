import Tuza.Short19KResidual

/-! # Long Y requests in §19

Only requests at a long demand enter its additional list. Short
incidences are already covered by the unconditional part of the Y rule.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J]
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace KRequest19

variable {D : Finset (Edges V)} (A : J → C.KRequest19 D) (l : Edges V → Sym2 V)

def yBox (S : Edges V) : Edges V :=
  ((univ.filter fun j => (A j).dest.val = S ∧ (A j).other = l S).image fun j => (A j).demand)

theorem yValid (S : Edges V) (e : Sym2 V) (he : e ∈ yBox A l S) :
    ∃ U t, C.PriorityJoin S U (l S) e t := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  obtain ⟨_,rfl,hh⟩ := mem_filter.mp hj
  rw [← hh]
  exact ⟨_,_,(A j).joined.flip⟩

theorem yCount (ha : ∀ j, (A j).dest.val ∈ D) :
    (∑ S ∈ D, (yBox A l S).card) ≤ Fintype.card J := by
  have hc := card_eq_sum_card_fiberwise (s := univ) (t := D) (f := fun j => (A j).dest.val)
    (fun j _ => ha j)
  rw [← card_univ,hc]
  refine sum_le_sum fun S _ => card_image_le.trans (card_le_card ?_)
  exact fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1⟩

end KRequest19

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
  (A : J → C.KRequest19 X.fanMembers)

include h hi in
theorem fan_receipts19 [Nonempty V] (ha : ∀ j, (A j).dest.val ∈ X.fanMembers) :
    X.PaidK19 P K A X.fanMembers (fun _ => fanLaw C)
      (169/2 * X.fanMembers.card + 9 * Fintype.card J)
      X.fanMembers.card := by
  obtain ⟨l,H⟩ := X.choose_Y
  have hl : ∀ S ∈ X.fanMembers, C.AtY S (l S) := fun S hs => H S (mem_sdiff.mp hs).1
  obtain ⟨B,Q,u,hb,hcost,hc⟩ := X.pay_Y_local h hi P K l (KRequest19.yBox A l) hl
    (fun S _ => KRequest19.yValid A l S)
  refine ⟨fun _ => C.tallyWeight u + X.totalOrders P Q,?_,fun _ =>
    ⟨B,Q,u,hb.relax (by decide) le_rfl,le_rfl,?_,?_⟩⟩
  · rw [Fintype.expect_const]
    exact hcost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (KRequest19.yCount A l ha)) (by norm_num)))
  · intro b σ c j hn hd
    obtain ⟨he,_,⟨U,g,t,W,ht,hg⟩,_⟩ := hc b σ c _ (ha j) _ _ _
      (partner (A j).joined h.feasible) hn hd
    have he' := (reverse_edges (A j).joined W ht h).1
    exact hg (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl,he⟩,he'.symm⟩)
  intro b σ c S hs T e k I _ hn hd
  obtain ⟨he,rfl,⟨U,f,r,J,rfl,_⟩,hq⟩ := hc b σ c S hs T e k I hn hd
  have hY : C.AtY S e := he.symm ▸ hl S hs
  refine ⟨rfl,U,f,r,J,rfl,hY,?_,(hY.restrictions h hi J).1,?_⟩
  · intro hu
    obtain ⟨hf,_⟩ := hc true σ c U hu _ f r (partner J h.feasible) hn hd
    have hz : C.AtY U f := hf.symm ▸ hl U hu
    exact hY.no_common h J hz.faces
  intro z hz
  subst U
  exact hq z f r J

end RegularIndex

end
end Tuza.ColorPlan

