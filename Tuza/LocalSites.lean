import Tuza.ConsentLocal

/-! # Combining local payments across sites (§23)

The charge at a site may exceed its actual purchase. A common draw is
chosen by minimizing the sum of the charges before taking the union.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q L M : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

/-- Price and support certificate for the *same* count. -/
def LocalPay (U : Finset (Fin (singleCount F))) (p : ℝ) (d : ℕ) (L : ℝ) : Prop :=
  ∃ (A : Bool → Cut.Trader V (Sym2 V)) (u : (V → Bool) → ℝ),
    (∀ (K : C.BlockKit) b σ c, ∀ i ∈ U, ∀ T e k, C.Incidence (X.entry i) T e k →
      ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → ¬ Disjoint T (A b c)) ∧
    Cut.Counts d L (A true) u ∧
    72 * (𝔼 c, u c) + 44 * (𝔼 c, ((A false c).card : ℝ)) ≤ p

/-- No bound on the locality of the tails rule is required. -/
def LocalShare (U : Finset (Fin (singleCount F))) (i : Fin (singleCount F)) (p : ℝ)
    (d : ℕ) :=
  ∃ P : SplitPurchase V, (Tuza.Requests.bill P : ℝ) ≤ p ∧ X.Agrees U i P ∧
    ∀ s, Cut.Reads d (fun c => (P true s c).card)

variable {X}

theorem LocalPay.weaken (H : X.LocalPay U p d L) (hp : p ≤ q) (hd : d ≤ a)
    (hL : L ≤ M) : X.LocalPay U q a M := by
  obtain ⟨A, u, ha, hu, hp'⟩ := H
  exact ⟨A, u, ha, hu.relax hd hL, hp'.trans hp⟩

theorem LocalPay.canPay (H : X.LocalPay U p d L) : X.CanPay U p := by
  obtain ⟨A, u, ha, hu, hp⟩ := H
  refine ⟨A, ha, le_trans ?_ hp⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ => hu.upper c)
    (by norm_num)) le_rfl

theorem LocalPay.union (H : X.LocalPay U p d L) (J : X.LocalPay W q a M) :
    X.LocalPay (U ∪ W) (p + q) (max d a) (L + M) := by
  obtain ⟨A, u, ha, hu, hp⟩ := H
  obtain ⟨B, v, hb, hv, hq⟩ := J
  refine ⟨fun b c => A b c ∪ B b c, _, ?_, hu.union hv, ?_⟩
  · intro K b σ c i hi T e k I hn hm hd
    rcases mem_union.mp hi with hU|hW
    · exact ha K b σ c i hU T e k I hn hm (hd.mono_right subset_union_left)
    exact hb K b σ c i hW T e k I hn hm (hd.mono_right subset_union_right)
  have hh : (𝔼 c, ((A false c ∪ B false c).card : ℝ)) ≤
      (𝔼 c, ((A false c).card : ℝ)) + 𝔼 c, ((B false c).card : ℝ) := by
    rw [← expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  rw [expect_add_distrib]
  linarith only [hp, hq, hh]

theorem CanPay.localize (H : X.CanPay U p) (D : Finset (Edges V))
    (hD : ∀ i ∈ U, C.NamedHeads (X.entry i) D) (hd : D.card * 3 ≤ d) :
    ∃ A : Bool → Cut.Trader V (Sym2 V), Cut.Reads d (A true) ∧
      (∀ (K : C.BlockKit) b σ c, ∀ i ∈ U, ∀ T e k, C.Incidence (X.entry i) T e k →
        ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → ¬ Disjoint T (A b c)) ∧
      72 * (𝔼 c, ((A true c).card : ℝ)) + 44 * (𝔼 c, ((A false c).card : ℝ)) ≤ p := by
  obtain ⟨A, ha, hp⟩ := H
  obtain ⟨Q, hQ, hq⟩ := (trace_local G D).cheapest (A true)
  refine ⟨fun b => if b then Q else A false, hQ.mono hd, ?_, ?_⟩
  · intro K b σ c i hi T e k I hn hm
    cases b
    · exact ha K false σ c i hi T e k I hn hm
    obtain ⟨t, ht, he⟩ := (hq c).2
    have hs := trace_secured I.1 (hD i hi K σ c T e k I hm) ht K σ
    change ¬Disjoint T (Q c)
    exact he.symm ▸ ha K true σ t i hi T e k I hn (fun h => hm (hs.mp h))
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (expect_le_expect fun c _ => Nat.cast_le.mpr (hq c).1) (by norm_num)) le_rfl) hp

theorem CanPay.on_list (H : X.CanPay {i} p) (D : Finset (Edges V))
    (hD : C.NamedHeads (X.entry i) D) (hd : D.card * 3 ≤ d)
    (U : Finset (Fin (singleCount F))) : X.LocalShare U i p d := by
  obtain ⟨A, hA, ha, hp⟩ := H.localize D (by simpa using hD) hd
  refine ⟨fun b _ c => A b c, ?_, ?_, fun _ => hA.map Finset.card⟩
  · rw [split_expectation, Fintype.expect_const]
    exact hp
  exact fun K b σ c _ T e k I hn hm hd =>
    False.elim (ha K b σ c i (mem_singleton_self _) T e k I hn hm hd)

variable (X)

theorem pay_local_empty (d : ℕ) : X.LocalPay ∅ 0 d 0 := by
  refine ⟨fun _ _ => ∅, fun _ => 0, by simp, ⟨by simp, Cut.IntegerBill.zero _ _⟩, by simp⟩

theorem pay_local_many {ι : Type*} (S : Finset ι) (U : ι → Finset (Fin (singleCount F)))
    (p L : ι → ℝ) (H : ∀ j ∈ S, X.LocalPay (U j) (p j) d (L j)) :
    X.LocalPay (S.biUnion U) (∑ j ∈ S, p j) d (∑ j ∈ S, L j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using X.pay_local_empty d
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi, sum_insert hi]
    simpa using (H _ (mem_insert_self _ _)).union (ih fun j hj => H _ (mem_insert_of_mem hj))

include h
theorem designated_local (D : C.Designations (X.entry i)) (H : X.Cooperates U i) :
    X.LocalShare U i 86 12 := by
  obtain ⟨P, hP, hc, hh⟩ := D.local_split h (X.splitSide i)
  refine ⟨P, by exact_mod_cast hP, ?_, fun s => (hc s).map Finset.card⟩
  intro K b σ c s T e k I hd hn hr
  obtain ⟨hp, hg⟩ := hh K b σ c s T e k I hn hr
  exact ⟨H I hd hp, hg⟩

theorem simultaneous_local (U : Finset (Fin (singleCount F))) (q : Fin (singleCount F) → ℝ)
    (H : ∀ i ∈ U, X.LocalShare U i (q i) d) :
    X.LocalPay U (∑ i ∈ U, q i) d U.card := by
  unfold LocalShare at H
  choose! P hP hp hloc using H
  have hh : (𝔼 s, ∑ i ∈ U, (72 * (𝔼 c, ((P i true s c).card : ℝ)) +
      44 * 𝔼 c, ((P i false s c).card : ℝ))) ≤ ∑ i ∈ U, q i := by
    rw [expect_sum_comm]
    exact sum_le_sum fun i hi => (split_expectation (P i)).symm.le.trans (hP i hi)
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty hh
  refine ⟨fun b => combine U P b s, _, ?_,
    Cut.Counts.purchases U (fun i => P i true s) (fun i hi => hloc i hi s), ?_⟩
  · intro K b σ c i hu T e k A hd hn
    exact X.settles h hp s K b σ c hu A hd hn
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← expect_sum_comm, ← expect_sum_comm] at hs
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (expect_le_expect fun c _ => ?_) (by norm_num))) hs
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

theorem designated_many (U : Finset (Fin (singleCount F)))
    (D : ∀ i ∈ U, C.Designations (X.entry i))
    (H : ∀ i ∈ U, X.Cooperates U i) :
    X.LocalPay U (86 * U.card) 12 U.card := by
  simpa only [sum_const, nsmul_eq_mul, mul_comm] using
    X.simultaneous_local h U (fun _ => 86) (fun i hi => X.designated_local h (D i hi) (H i hi))

end
end Tuza.ColorPlan.RegularIndex
