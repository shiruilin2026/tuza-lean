import Tuza.MultipleIndependentLocal

/-! # Funding only the promises of givers previously covered independently -/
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




def remoteProviders : SiteSet F := X.givers \ X.localProviders

def remoteCharge (j i : Fin (singleCount F)) : ℝ :=
  if i = j then 18 * X.remoteProviders.card else 0

def remoteFund (j : Fin (singleCount F)) : Contract C :=
  fun i _ _ b _ T => b = true ∧
    ((i = j ∧ ∃ k ∈ X.remoteProviders, X.Gives k T) ∨
      (i ∈ X.localProviders ∧ X.Gives i T))

theorem remote_empty (hij : i ≠ j) (hn : i ∉ X.localProviders) :
    ∀ w s b c T, ¬X.remoteFund j i w s b c T := by
  rintro w s b c T ⟨_,⟨hh,_⟩|⟨hh,_⟩⟩
  · exact hij hh
  exact hn hh

include h hi

theorem remote_pooled :
    ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤ 18 * X.remoteProviders.card ∧
      ∀ σ c T, (∃ i ∈ X.remoteProviders, X.Gives i T) →
        ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  have hh := fun i : X.remoteProviders => X.single_head_offer h hi K
    (mem_sdiff.mp i.property).1
    (fun h' => (mem_sdiff.mp i.property).2 (mem_inter.mpr ⟨X.double_sub h',X.double_out h hi h'⟩))
  choose Y hY hZ using hh
  let Z := MarkBuy.pack (C := C) Y
  refine ⟨Z,?_,?_⟩
  · have hp : markBill (C := C) Z ≤ 18 * X.remoteProviders.card := by
      refine (MarkBuy.pack_bound (C := C) Y).trans
        ((sum_le_sum (fun i _ => hY i)).trans ?_)
      simp [mul_comm]
    exact_mod_cast hp
  rintro σ c T ⟨i,hi,hT⟩ hs hd
  refine hZ ⟨i,hi⟩ σ c T hT hs (hd.mono_right ?_)
  exact fun _ ha => mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,ha⟩

theorem remote_assist (hj : j ∈ X.outsiders X.paidSitesAll)
    (hn : i ∉ X.localProviders) {z : ℝ} (H : X.HeadPaid K P X.paidSitesAll L true i z) :
    X.NetClaim K P X.paidSitesAll L (X.remoteFund j) i (z + X.remoteCharge j i) := by
  obtain ⟨Y,hp,hY⟩ := X.remote_pooled h hi K
  let Z : C.MarkBuy := if i = j then Y else fun _ _ _ => ∅
  have hz : (markBill (C := C) Z : ℝ) ≤ X.remoteCharge j i := by
    by_cases h : i = j
    · simpa only [Z,remoteCharge,h,↓reduceIte] using hp
    simp [Z,h,remoteCharge,markBill]
  obtain ⟨R',Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ Z b σ c
  refine ⟨R',Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.remoteCharge j i := by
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
    obtain ⟨rfl,ht⟩ := hm
    obtain ⟨hij,ht⟩ := ht.resolve_right fun hh => hn hh.1
    have h₀ := hh.mono_right subset_union_right
    rw [show Z = Y by simp [Z,hij]] at h₀
    exact hY _ _ _ ht hx h₀
  intro b σ c s T e k I hd hs hh
  refine (hA w b σ c s T e k I hd hs (hh.mono_right subset_union_left)).imp_left ?_
  rintro ⟨_,rfl,m,hm,hg⟩
  by_cases hx : m ∈ X.localProviders
  · exact ⟨m,(mem_inter.mp hx).2,rfl,.inr ⟨hx,hg⟩⟩
  exact ⟨j,hj,rfl,.inl ⟨rfl,m,mem_sdiff.mpr ⟨hm,hx⟩,hg⟩⟩

theorem remote_local (hu : i ∈ X.localProviders) (hij : i ≠ j) :
    X.NetClaim K P X.paidSitesAll L (X.remoteFund j) i (411/4) := by
  apply X.independent_local h hi K P _ _ hu
  rintro w s b c T ⟨hb,ht⟩
  exact ⟨hb,(ht.resolve_left (fun hh => hij hh.1)).2⟩

variable (q : Fin (singleCount F) → ℝ)

def regionalPrice (i : Fin (singleCount F)) :=
  if i ∈ X.claimPending then 86 + q i else if i ∈ X.localProviders then 411/4 else X.claimPrice i

include h hi

theorem regional_balance :
    X.balanceGap X.paidSitesAll (X.regionalPrice q) ≤
      (∑ i ∈ X.claimPending, q i) + X.extraCredit + 67/4 * X.localProviders.card := by
  have hd := X.provider_disjoint h hi
  have hR : X.localProviders ⊆ X.outsiders X.paidSitesAll := inter_subset_right
  have hp : X.balanceGap X.paidSitesAll (X.regionalPrice q) =
      X.balanceGap X.paidSitesAll (X.providerPrice X.localProviders q) +
      121/4 * X.localProviders.card := by
    unfold balanceGap
    rw [mul_comm,← nsmul_eq_mul,← sum_const,← inter_eq_right.mpr hR,← sum_ite_mem,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases ht : i ∈ X.localProviders
    · simp only [providerPrice,regionalPrice,mem_inter,hR ht,ht,true_and,disjoint_right.mp hd ht,↓reduceIte]
      norm_num
    simp [providerPrice,regionalPrice,ht]
  linarith only [hp,X.provider_balance h hi q]

end
end Tuza.ColorPlan.RegularIndex

