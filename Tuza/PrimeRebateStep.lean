import Tuza.PrimeRebateNetwork

/-! # Purchases already met by the joint list can be used in outside claims -/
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

variable (M : Contract C)
variable {v : CoinSet F} {w : JointDraw V} {s : Draw (ContactIndex V)} {z : ℝ}

open Credits (bit halfPow)
variable (L' : C.KLabels X.shortMembers) (N : ShortGrouping X.shortMembers L'.red L'.spoke)
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)} (Q : X.Orders)

def SuppliesFree (K : C.BlockKit) (Y : C.MarkBuy) :=
  ∀ σ c T, C.FreeHead T → C.Contact T → ¬K.secured true σ c T → ¬Disjoint T (Y true σ c)

def RebateSweep (i : Fin (singleCount F)) (p : ℝ) : Prop :=
  ∃ (R : C.TicketSite (X.entry i)) (Q : CoinSet F → JointDraw V → X.Orders)
    (A : CoinSet F → JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 v, 𝔼 w, X.ClaimCost P (Q v) (A v) w) + R.fineFee ≤ p ∧
      (∀ v w (Y : C.MarkBuy), SuppliesFree K Y → X.SweepStep K D L M v i w R (Q v w)
        (fun s b σ c => A v w s b σ c ∪ Y b σ c)) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem rebate_of_fine (H : X.FineSweep K P D L M i z) :
    X.RebateSweep K P D L M i z := by
  obtain ⟨R,Q,A,hq,hA,hR⟩ := H
  refine ⟨R,Q,A,hq,?_,hR⟩
  intro v w Y _
  exact ⟨fun b σ c s T hm hn hh =>
    (hA v w).1 b σ c s T hm hn (hh.mono_right subset_union_left),
    fun b σ c s T e k I hd hn hh =>
    (hA v w).2 b σ c s T e k I hd hn (hh.mono_right subset_union_left)⟩

include h hi

theorem rebate_assist (hj : j ∈ X.outsiders X.paidSitesAll)
    (hn : i ∉ X.localProviders) (hu : i ∉ X.uSites) {z : ℝ}
    (H : X.PrimePaid K P X.paidSitesAll L i z) :
    X.RebateSweep K P X.paidSitesAll L (X.remoteFund j) i (z + X.remoteCharge j i) := by
  obtain ⟨Y,hp,hY⟩ := X.remote_pooled h hi K
  let Z : C.MarkBuy := if i = j then Y else fun _ _ _ => ∅
  have hz : (markBill (C := C) Z : ℝ) ≤ X.remoteCharge j i := by
    by_cases h : i = j
    · simpa only [Z,remoteCharge,h,↓reduceIte] using hp
    simp [Z,h,remoteCharge,markBill]
  obtain ⟨R',Q,A,hq,hA,hR⟩ := H
  let B (w : JointDraw V) (s : Draw (ContactIndex V)) : C.MarkBuy :=
    fun b σ c => A w s b σ c ∪ Z b σ c
  have hcost : (𝔼 w, X.ClaimCost P Q B w) + R'.netFee ≤ z + X.remoteCharge j i := by
    have hs (w) : X.ClaimCost P Q B w ≤ X.ClaimCost P Q A w + X.remoteCharge j i := by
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
  refine ⟨R',fun _ => Q,fun v w s => B w (X.localSwap i (v,s)).2,
    ?_,?_,hR⟩
  · rw [X.local_cost h P i]
    exact (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R'.fine_le)).trans hcost
  intro v w W hW
  constructor
  · intro b σ c s T hm hx hh
    obtain ⟨rfl,ht⟩ := hm
    obtain ⟨hij,ht⟩ := ht.resolve_right fun hh => hn hh.1
    have h₀ := (hh.mono_right subset_union_left).mono_right subset_union_right
    rw [show Z = Y by simp [Z,hij]] at h₀
    exact hY _ _ _ ht hx h₀
  intro b σ c s T e k I hd hs hh
  have ha : Disjoint T (A w (X.localSwap i (v,s)).2 b σ c) :=
    (hh.mono_right subset_union_left).mono_right subset_union_left
  rcases hA w b σ c _ T e k I hd hs ha with ⟨rfl,⟨m,hm,hg⟩|he⟩|hb|hr|⟨hf,hg⟩
  · by_cases hx : m ∈ X.localProviders
    · exact .inl ⟨m,(mem_inter.mp hx).2,rfl,.inr ⟨hx,hg⟩⟩
    exact .inl ⟨j,hj,rfl,.inl ⟨rfl,m,mem_sdiff.mpr ⟨hm,hx⟩,hg⟩⟩
  · exact False.elim (hW σ c T he I.2.1 hs (hh.mono_right subset_union_right))
  · exact .inr (.inl hb)
  · exact .inr (.inr (.inl hr))
  refine .inr (.inr (.inr ⟨hf,fun ht => ⟨(hg ht).1,?_⟩⟩))
  simp only [grants,splitRule,issued,X.sweepDraw_here h hu I]
  exact (hg ht).2

end
end Tuza.ColorPlan.RegularIndex
