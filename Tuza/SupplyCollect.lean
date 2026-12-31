import Tuza.SupplyAssist

/-! # Buying the promises made outside a set of local payers -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}




variable (E : Edges V) (R : SiteSet F)

def publicDue (b : Bool) (T : Edges V) : Prop :=
  (∃ a ∈ E, a ∈ T) ∨ (b = false ∧ ∃ i ∈ X.givers \ R, X.Gives i T)

def publicCost : ℝ :=
  58 * E.card + 11 * X.givers.card + 11 * X.doubleGivers.card - 22 * R.card

theorem giver_sum (hr : R ⊆ X.doubleGivers) :
    (∑ i ∈ X.givers \ R, (if i ∈ X.doubleGivers then (22:ℚ) else 11)) =
      11 * (X.givers.card : ℚ) + 11 * X.doubleGivers.card - 22 * R.card := by
  have hg := hr.trans X.double_sub
  rw [sum_sdiff_eq_sub hg]
  have ht (i : Fin (singleCount F)) : (if i ∈ X.doubleGivers then (22:ℚ) else 11) =
      11 + (if i ∈ X.doubleGivers then 11 else 0) := by split <;> norm_num
  simp_rw [ht]
  have h₁ : X.givers.filter (· ∈ X.doubleGivers) = X.doubleGivers := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr X.double_sub]
  have h₂ : R.filter (· ∈ X.doubleGivers) = R := by
    rw [filter_mem_eq_inter,inter_eq_left.mpr hr]
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,h₁,h₂]
  simp only [sum_const,nsmul_eq_mul]
  ring


include h hi in
theorem public_supply (he : E ⊆ C.blue) (hr : R ⊆ X.doubleGivers) :
    ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤ X.publicCost E R ∧
      ∀ b σ c T, X.publicDue E R b T → ¬K.secured b σ c T → ¬Disjoint T (Y b σ c) := by
  have hh := fun i : ↥(X.givers \ R) => X.give_bound h hi K (mem_sdiff.mp i.property).1
  choose Y hY hZ using hh
  let W := sharedPay (C := C) E
  let Z := MarkBuy.pack (C := C) Y
  have hw : markBill (C := C) W ≤ 58 * E.card := by
    refine (MarkBuy.pack_bound (C := C)
      (fun a : E => fun _ _ => longCross a.val)).trans ?_
    have hh (a : E) : markBill (C := C) (fun _ _ => longCross a.val) = 58 :=
      longCross_bill C (h.feasible.occupied_edges (in_old_support (mem_sdiff.mp (he a.property)).1))
    simp [hh,mul_comm]
  have hz : markBill (C := C) Z ≤ 11 * X.givers.card + 11 * X.doubleGivers.card - 22 * R.card := by
    refine (MarkBuy.pack_bound (C := C) Y).trans
      ((sum_le_sum (fun i _ => hY i)).trans ?_)
    change (∑ i ∈ (X.givers \ R).attach, (if i.val ∈ X.doubleGivers then (22:ℚ) else 11)) ≤ _
    rw [sum_attach _ (fun i => if i ∈ X.doubleGivers then (22:ℚ) else 11),X.giver_sum R hr]
  refine ⟨fun b σ c => W b σ c ∪ Z b σ c,?_,?_⟩
  · have hp := (Rat.cast_le (K := ℝ)).mpr
      ((MarkBuy.union_bound (C := C) W Z).trans (add_le_add hw hz))
    push_cast at hp
    unfold publicCost
    linarith only [hp]
  rintro b σ c T (hT|⟨rfl,i,hi,hT⟩) hs hd
  · exact shared_hits K he hT hs (hd.mono_right subset_union_left)
  refine hZ ⟨i,hi⟩ σ c T hT hs ((hd.mono_right subset_union_right).mono_right ?_)
  exact fun _ ha => mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,ha⟩

end
end Tuza.ColorPlan.RegularIndex
