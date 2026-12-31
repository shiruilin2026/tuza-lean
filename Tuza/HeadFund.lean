import Tuza.HeadOffers

/-! # A single pooled purchase for all the heads promises -/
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




def promiseCost : ℝ := 18 * X.givers.card + 18 * X.doubleGivers.card

def promiseCharge (j i : Fin (singleCount F)) : ℝ :=
  if i = j then X.promiseCost else 0

def promiseFund (j : Fin (singleCount F)) : Contract C :=
  fun i _ _ b _ T => i = j ∧ b = true ∧ X.offSite T

include h hi

theorem pooled_promises :
    ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤ X.promiseCost ∧
      ∀ σ c T, X.offSite T → ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  have hh := fun i : X.givers => X.head_offer h hi K i.property
  choose Y hY hZ using hh
  let Z := MarkBuy.pack (C := C) Y
  refine ⟨Z,?_,?_⟩
  · have hp : markBill (C := C) Z ≤ 18 * X.givers.card + 18 * X.doubleGivers.card := by
      refine (MarkBuy.pack_bound (C := C) Y).trans
        ((sum_le_sum (fun i _ => hY i)).trans ?_)
      change (∑ i ∈ X.givers.attach, (if i.val ∈ X.doubleGivers then (36:ℚ) else 18)) ≤ _
      rw [sum_attach _ (fun i => if i ∈ X.doubleGivers then (36:ℚ) else 18)]
      have ht (i : Fin (singleCount F)) : (if i ∈ X.doubleGivers then (36:ℚ) else 18) =
          18 + (if i ∈ X.doubleGivers then 18 else 0) := by split <;> norm_num
      simp_rw [ht]
      rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr X.double_sub,
        sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      exact le_of_eq (by ring)
    unfold promiseCost
    exact_mod_cast hp
  rintro σ c T ⟨i,hi,hT⟩ hs hd
  refine hZ ⟨i,hi⟩ σ c T hT hs (hd.mono_right ?_)
  exact fun _ ha => mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,ha⟩


theorem promise_assist (hj : j ∈ X.outsiders X.paidSitesAll)
    {z : ℝ} (H : X.HeadPaid K P X.paidSitesAll L true i z) :
    X.NetClaim K P X.paidSitesAll L (X.promiseFund j) i (z + X.promiseCharge j i) := by
  obtain ⟨Y,hp,hY⟩ := X.pooled_promises h hi K
  let Z : C.MarkBuy := if i = j then Y else fun _ _ _ => ∅
  have hz : (markBill (C := C) Z : ℝ) ≤ X.promiseCharge j i := by
    by_cases h : i = j
    · simpa only [Z,promiseCharge,h,↓reduceIte] using hp
    simp [Z,h,promiseCharge,markBill]
  obtain ⟨R',Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ Z b σ c
  refine ⟨R',Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.promiseCharge j i := by
      have hu := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) (A w s) (Z)
      rw [expect_add_distrib,Fintype.expect_const] at hu
      have hv := (Rat.cast_le (K := ℝ)).mpr hu
      rw [Rat.cast_add] at hv
      unfold ClaimCost B
      linarith only [hv,hz]
    have ht := expect_le_expect (s := univ) fun w _ => hs w
    conv_rhs at ht => rw [expect_add_distrib,Fintype.expect_const]
    linarith only [ht,hq]
  intro w
  constructor
  · intro b σ c s T hm hx hh
    obtain ⟨hij,rfl,ht⟩ := hm
    have h₀ := hh.mono_right subset_union_right
    rw [show Z = Y by simp [Z,hij]] at h₀
    exact hY _ _ _ ht hx h₀
  intro b σ c s T e k I hd hs hh
  exact (hA w b σ c s T e k I hd hs (hh.mono_right subset_union_left)).imp_left
    (fun ht => ⟨j,hj,rfl,ht.2⟩)

end
end Tuza.ColorPlan.RegularIndex
