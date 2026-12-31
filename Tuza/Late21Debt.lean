import Tuza.Late21Batch

/-! # Removing a paid collection of graph sites from the §19 residual -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
variable (X : C.RegularIndex) (E : Finset (Edges V)) {i : Fin (singleCount F)}

def after21 := X.residual19.filter fun i => X.entry i ∉ E
def debt21 := ∑ i ∈ X.after21 E, (X.poolPrice X.paidSitesAll i - 86)
def totalAfter21 := X.paidSitesAll ∪ (E ∪ (X.zGroup19 ∪ X.dGroup19))

include h hi in
theorem residual_out19 : X.residual19 ⊆ X.outsiders X.total19 := by
  rw [X.otherSites19]
  intro i hi'
  obtain ⟨hp,hd⟩ := mem_sdiff.mp hi'
  refine mem_sdiff.mpr ⟨X.pending_smaller (X.page_pending_sub hp),fun hx => ?_⟩
  obtain ⟨Z⟩ := (mem_filter.mp ((mem_union.mp hx).resolve_right hd)).2
  exact (mem_filter.mp hp).2 (X.fan_kept h hi Z.shape Z.fan)

theorem otherAfter21 :
    X.outsiders (X.totalAfter21 E) = (X.outsiders X.total19).filter (fun i => X.entry i ∉ E) := by
  ext i
  simp only [outsiders,totalAfter21,total19,mem_filter,mem_union]
  tauto

variable (he : E ⊆ X.residual19.image X.entry)
include h hi he
theorem decrease21 : X.balanceGap (X.totalAfter21 E) X.pagePrice ≤ X.debt21 E + X.extraCredit := by
  let D := X.residual19.filter fun i => X.entry i ∈ E
  have heq : X.after21 E = X.residual19 \ D := by
    ext i
    simp only [after21,D,mem_sdiff,mem_filter]
    tauto
  have ho : X.outsiders (X.totalAfter21 E) ⊆ X.outsiders X.total19 \ D := by
    rw [X.otherAfter21]
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
      fun hd => (mem_filter.mp hi).2 (mem_filter.mp hd).2⟩
  have hd : D ⊆ X.residual19 := filter_subset _ _
  have hb : D ⊆ X.outsiders X.total19 := hd.trans (X.residual_out19 h hi)
  have hc : ∀ i ∈ D, X.pagePrice i = X.poolPrice X.paidSitesAll i :=
    fun i hi => ite_eq_right (mem_filter.mp (mem_sdiff.mp (hd hi)).1).2
  have hu : X.outsiders (X.totalAfter21 E) = X.outsiders X.total19 \ D := by
    apply Subset.antisymm ho
    rw [X.otherAfter21]
    intro i hi
    refine mem_filter.mpr ⟨(mem_sdiff.mp hi).1,fun he' => ?_⟩
    have hE : X.entry i ∈ E := he'
    obtain ⟨j,hj,hij⟩ := mem_image.mp (he hE)
    obtain rfl := X.entry.injective hij
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hj,hE⟩)
  have hs := X.shortfall19 h hi
  change X.balanceGap X.total19 X.pagePrice ≤
    (∑ i ∈ X.residual19, (X.poolPrice X.paidSitesAll i - 86)) + X.extraCredit at hs
  rw [balanceGap,hu,sum_sdiff_eq_sub hb,debt21,heq,sum_sdiff_eq_sub hd,
    sum_congr (s₁ := D) (s₂ := D) (f := fun i => X.pagePrice i - 86)
      (g := fun i => X.poolPrice X.paidSitesAll i - 86) rfl (fun i hi => by rw [hc i hi])]
  unfold balanceGap at hs
  linarith only [hs]

theorem outside_after21 : Disjoint X.total19 E := by
  refine disjoint_left.mpr fun S hs hS => ?_
  obtain ⟨i,hi',rfl⟩ := mem_image.mp (he hS)
  exact (mem_filter.mp (X.residual_out19 h hi hi')).2 hs

theorem subAfter21 : X.totalAfter21 E ⊆ X.further.image X.entry := by
  rw [totalAfter21,union_left_comm]
  exact union_subset (he.trans (image_mono _ ((X.residual_out19 h hi).trans
    (filter_subset _ _)))) X.sub19

theorem cardAfter21 :
    (X.totalAfter21 E).card = E.card + X.total19.card := by
  rw [totalAfter21,union_left_comm]
  exact card_union_of_disjoint (X.outside_after21 h hi E he).symm

end RegularIndex
end
end Tuza.ColorPlan
