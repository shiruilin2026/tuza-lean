import Tuza.LocalSites
import Tuza.RepeatedFans

/-! # Parity purchases for Hall choices, strong singles and repeated fans -/
namespace Tuza
open Finset Sym2 FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V} {e f r : Sym2 V}

namespace Cut
omit [DecidableEq V] [Fintype V] in
theorem Reads.select (G : SimpleGraph V) (S : Edges V) (b : Bool) :
    Reads (S.card * 2) (fun c => Cut.select G c S b) := by
  classical
  refine Reads.over S (fun r c => Cut.same c r) (fun i _ => Reads.same i) _ ?_
  intro c t h
  ext r
  by_cases hr : r ∈ S
  · simp [Cut.select, h _ hr]
  simp [Cut.select, hr]

omit [DecidableEq V] in
theorem select_integer (G : SimpleGraph V) (S : Edges V) (b : Bool) :
    IntegerBill 2 S.card (fun x => ((select G (color x) S b).card : ℝ)) := by
  have hh := IntegerBill.list (prune G S)
    (fun e x => ((if same (color x) e = b then 1 else 0 : ℕ) : ℝ))
    (fun i _ => IntegerBill.natural ((Reads.same i).map (fun t => if t = b then 1 else 0)))
  rw [mul_one] at hh
  simpa only [select, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_boole] using
    hh.relax le_rfl (Nat.cast_le.mpr (prune_card G S))

omit [DecidableEq V] in
theorem select_count (G : SimpleGraph V) (S : Edges V) (b : Bool) :
    Counts 2 S.card (fun c => select G c S b) (fun c => (select G c S b).card) :=
  ⟨fun _ => le_rfl, select_integer G S b⟩

theorem red_local {A : Finset V} {n : ℕ} (hA : A.card ≤ 2 * n) (r : Sym2 V) :
    Reads 6 (redPayment r A (decide (3 ≤ n))) := by
  by_cases hn : 3 ≤ n
  · obtain ⟨W, hw, h⟩ := Reads.same r
    exact ⟨W, hw.trans (by decide), fun c t ht => by simp [redPayment, hn, h c t ht]⟩
  induction r using Sym2.ind with | h u v =>
  refine ⟨insert u (insert v A), ?_, ?_⟩
  · have := card_insert_le u (insert v A)
    have := card_insert_le v A
    omega
  intro c t h
  have hu := h u (by simp)
  have hv := h v (by simp)
  have ha : (∃ w ∈ A, ∃ p ∈ s(u, v), c w ≠ c p) ↔
      ∃ w ∈ A, ∃ p ∈ s(u, v), t w ≠ t p := by
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    simp only [h w (by simp [hw])]
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    rcases Sym2.mem_iff.mp hp with rfl|rfl <;> simp [hu, hv]
  simp only [redPayment, ha, same_mk, hu, hv]
  congr 1
end Cut

theorem FullCut.Single.head_local {k : ℕ} (A : Single V k) (G : SimpleGraph V) :
    Cut.Reads 4 (A.buy G true) := by
  have hr (e : Sym2 V) : Cut.Reads 2 (A.rightPay G true e) := by
    unfold Single.rightPay
    cases A.kind e
    · simpa using Cut.Reads.select G {e} true
    exact Cut.Reads.const _
  have hR : Cut.Reads (A.choose.right.card * 2)
      (fun c => A.choose.right.biUnion fun q => A.rightPay G true q c) := by
    refine Cut.Reads.over A.choose.right (A.rightPay G true) (fun i _ => hr i) _ ?_
    intro c t h
    exact biUnion_congr rfl h
  have := A.choose.size
  exact ((Cut.Reads.select G A.choose.left false).binary hR).mono (by omega)

namespace ColorPlan.RegularIndex
variable (X : C.RegularIndex) {U : Finset (Fin (singleCount F))} {i : Fin (singleCount F)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

include h hi

theorem ordinary_local (U : Finset (Fin (singleCount F))) :
    X.LocalPay U (116 * U.card) 4 U.card := by
  have hh (i : Fin (singleCount F)) : X.LocalPay {i} 116 4 1 := by
    let A := X.ordinary h hi i
    refine ⟨A.buy G, _, ?_, Cut.Counts.of_purchase (A.head_local G), ?_⟩
    · intro K b σ c j hj T e k I hn hm
      obtain rfl := mem_singleton.mp hj
      exact X.ordinary_hit h hi K b c σ I ⟨_, I, hn⟩ hm
    simpa [A, ordinaryPay] using X.ordinary_cost h hi {i}
  simpa [sum_const, nsmul_eq_mul, mul_comm] using
    X.pay_local_many U (fun i => {i}) (fun _ => 116) (fun _ => 1) (fun i _ => hh i)

theorem simple_local :
    X.LocalPay X.simple (116 * X.simple.card) 2 (2 * X.simple.card) := by
  have hh := (Cut.select_count G X.simpleEdges false).relax le_rfl
    (Nat.cast_le.mpr (X.simple_size h))
  rw [Nat.cast_mul, Nat.cast_ofNat] at hh
  refine ⟨fun _ => X.simplePay, _, ?_, hh, ?_⟩
  · intro K b σ c i hU T e k I _ hm hd
    have he : e ∈ T := I.demand_mem
    exact disjoint_left.mp hd he (paid_mem (triangle_subset_edges G I.1 he)
      (X.simple_demand h hi hU I) (I.unpaid hm).1)
  change 72 * (𝔼 c, ((X.simplePay c).card : ℝ)) + 44 * (𝔼 c, ((X.simplePay c).card : ℝ)) ≤ _
  linarith only [X.simple_cost h]

theorem repeated_local (L : Fin (singleCount F) → Sym2 V)
    (H : ∀ i ∈ U, C.FanWitness (X.entry i) (L i) r) (hn : 2 ≤ U.card) :
    X.LocalPay U (86 * U.card) 6 (U.card + (1:ℝ)) := by
  let Y := U.image L
  let A := Cut.endpoints Y
  let wide := decide (3 ≤ U.card)
  let pay (c : V → Bool) := Cut.select G c Y false ∪ Cut.redPayment r A wide c
  have hY : Y.card ≤ U.card := card_image_le
  have hA : A.card ≤ 2 * U.card :=
    (Cut.endpoints_card Y).trans (Nat.mul_le_mul_left _ hY)
  have hl := (Cut.select_count G Y false).relax le_rfl (Nat.cast_le.mpr hY)
  have hv := Cut.Counts.of_purchase (Cut.red_local hA r)
  refine ⟨fun _ => pay, _, ?_, hl.union hv, ?_⟩
  · intro K b σ c i hu T e k I _ hm hd
    have hsub : (L i).toFinset ⊆ A :=
      subset_biUnion_of_mem Sym2.toFinset (mem_image_of_mem L hu)
    apply (H i hu).protection h hi I hm hsub wide (hd.mono_right
      (union_subset_union _ (Subset.refl _)))
    intro z hz
    obtain ⟨hs, hx⟩ := mem_filter.mp hz
    obtain ⟨hs, hg⟩ := Cut.mem_prune.mp hs
    obtain rfl := mem_singleton.mp hs
    exact paid_mem hg (mem_image_of_mem L hu) hx
  obtain ⟨i, hu⟩ := card_pos.mp (by omega : 0 < U.card)
  have he := (H i hu).red_actual.1
  have ha : ∀ p ∈ r, p ∉ A := by
    intro p hp hm
    obtain ⟨f, hf, hp'⟩ := mem_biUnion.mp hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hf
    exact (H j hj).red_actual.2 p hp (mem_toFinset.mp hp')
  have hr : 116 * (𝔼 c, ((Cut.redPayment r A wide c).card : ℚ)) ≤ 28 * U.card :=
    Cut.red_group he ha hn hA
  have hh : 116 * (𝔼 c, ((Cut.redPayment r A wide c).card : ℝ)) ≤ 28 * U.card := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hr
    simp only [Fintype.expect_eq_sum_div_card] at hh ⊢
    push_cast at hh
    exact hh
  have hp := expect_le_expect (s := univ) fun c _ => (hl.union hv).upper c
  rw [expect_add_distrib] at hp ⊢
  change (𝔼 c, ((pay c).card : ℝ)) ≤ (𝔼 c, ((Cut.select G c Y false).card : ℝ)) +
    𝔼 c, ((Cut.redPayment r A wide c).card : ℝ) at hp
  unfold wide at hp hh
  linarith only [hh, hp, ((paid_select G Y false).mono hY).real]

end ColorPlan.RegularIndex
end
end Tuza
