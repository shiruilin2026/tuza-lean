import Tuza.MultiplePrimeFinePool

/-! # Combining provider purchases with one extra crossing at a blocking site -/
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






def primePoolCharge (j i : Fin (singleCount F)) : ℝ :=
  if i = j then 18 * X.remoteProviders.card + 36 * (X.reserveSites \ X.givers).card else 0

def primePoolFund (j : Fin (singleCount F)) : Contract C :=
  fun i _ _ b _ T => b = true ∧
    ((i = j ∧ ((∃ k ∈ X.remoteProviders, X.Gives k T) ∨ C.FreeHead T)) ∨
      (i ∈ X.localProviders ∧ X.Gives i T))

theorem prime_pool_empty (hij : i ≠ j) (hn : i ∉ X.localProviders) :
    ∀ w s b c T, ¬X.primePoolFund j i w s b c T := by
  rintro w s b c T ⟨_,⟨hh,_⟩|⟨hh,_⟩⟩
  · exact hij hh
  exact hn hh

include h hi


theorem free_combined :
    ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤
      18 * X.remoteProviders.card + 36 * (X.reserveSites \ X.givers).card ∧
      ∀ σ c T, ((∃ i ∈ X.remoteProviders, X.Gives i T) ∨ C.FreeHead T) →
        ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  obtain ⟨A,hA,hA'⟩ := X.remote_pooled h hi K
  obtain ⟨B,hB,hB'⟩ := X.free_pooled h hi K
  refine ⟨fun b σ c => A b σ c ∪ B b σ c,?_,?_⟩
  · have hx := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) A B)
    rw [Rat.cast_add] at hx
    exact hx.trans (add_le_add hA hB)
  rintro σ c T (ht|ht) hs hd
  · exact hA' σ c T ht hs (hd.mono_right subset_union_left)
  exact hB' σ c T ht hs (hd.mono_right subset_union_right)

theorem prime_pool_assist (hj : j ∈ X.outsiders X.paidSitesAll)
    (hn : i ∉ X.localProviders) {z : ℝ} (H : X.PrimePaid K P X.paidSitesAll L i z) :
    X.NetClaim K P X.paidSitesAll L (X.primePoolFund j) i (z + X.primePoolCharge j i) := by
  obtain ⟨Y,hp,hY⟩ := X.free_combined h hi K
  let Z : C.MarkBuy := if i = j then Y else fun _ _ _ => ∅
  have hz : (markBill (C := C) Z : ℝ) ≤ X.primePoolCharge j i := by
    by_cases h : i = j
    · simpa only [Z,primePoolCharge,h,↓reduceIte] using hp
    simp [Z,h,primePoolCharge,markBill]
  obtain ⟨R',Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ Z b σ c
  refine ⟨R',Q,B,?_,?_,hR⟩
  · have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.primePoolCharge j i := by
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
  rintro ⟨rfl,⟨m,hm,hg⟩|he⟩
  case inr => exact ⟨j,hj,rfl,.inl ⟨rfl,.inr he⟩⟩
  by_cases hx : m ∈ X.localProviders
  · exact ⟨m,(mem_inter.mp hx).2,rfl,.inr ⟨hx,hg⟩⟩
  exact ⟨j,hj,rfl,.inl ⟨rfl,.inl ⟨m,mem_sdiff.mpr ⟨hm,hx⟩,hg⟩⟩⟩

theorem prime_pool_local (hu : i ∈ X.localProviders) (hij : i ≠ j) :
    X.NetClaim K P X.paidSitesAll L (X.primePoolFund j) i (411/4) := by
  apply X.independent_local h hi K P _ _ hu
  rintro w s b c T ⟨hb,ht⟩
  exact ⟨hb,(ht.resolve_left (fun hh => hij hh.1)).2⟩


end
end Tuza.ColorPlan.RegularIndex
