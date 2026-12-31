import Tuza.LocalHeadGroup

/-! # Simultaneous K payments with a separate integer charge per shared label -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace KLabels
variable {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Edges V))
    (K : C.BlockKit) (X : C.RegularIndex) (P : X.Plans)

def LocalSettles (A : Finset (Edges V)) (Y : PageDraw V → C.MarkBuy)
    (Q : PageDraw V → X.Orders) (u : PageDraw V → C.MarkTally) : Prop :=
  (∀ π, C.MarkBound (Y π) (u π) 9 (2 * A.card)) ∧
  (𝔼 π, (C.tallyWeight (u π) + X.totalOrders P (Q π))) ≤ ∑ S ∈ A, L.budget pre S ∧
  ∀ π coin σ c, ∀ S ∈ A, ∀ T g k, C.Incidence S T g k → ¬K.secured coin σ c T →
    Disjoint T (Y π coin σ c) → L.referral M pre π coin S T g ∧
      ∀ z b t, C.PriorityJoin S (X.single z) g b t → T = {g, b, t} →
        ∀ w, g ∈ (Q π w z b).active coin

include h

theorem shared_local {x : Sym2 V ⊕ Sym2 V} (hc : 2 ≤ (M.group x).card) :
    ∃ Y Q u, L.LocalSettles M pre K X P (M.group x) Y Q u := by
  obtain ⟨Z, B, hp, hc', hcov⟩ := L.local_group h M K hc
  let A : C.MarkBuy := fun coin σ c => Z c ∪ MarkBuy.pack B coin σ c
  let u : C.MarkTally := fun coin σ c =>
    ((Z c).card : ℝ) + ∑ i, ((B i coin σ c).card : ℝ)
  refine ⟨fun _ => A, fun _ => X.noRequests, fun _ => u, ?_, ?_, ?_⟩
  · intro π
    refine ⟨fun coin σ c => ?_, fun σ => (hc' σ).terms.relax (by decide) ?_⟩
    · have hZ : (MarkBuy.pack B coin σ c).card ≤ ∑ i, (B i coin σ c).card :=
        card_biUnion_le
      have hs := (card_union_le (Z c) (MarkBuy.pack B coin σ c)).trans
        (Nat.add_le_add_left hZ _)
      dsimp only [A, u]
      exact_mod_cast hs
    have hh : (2 : ℝ) ≤ (M.group x).card := by exact_mod_cast hc
    linarith
  · have hh := sum_le_sum (s := M.group x) fun S _ => L.budget_min pre S
    rw [sum_const, nsmul_eq_mul, mul_comm] at hh
    simp only [X.no_orders, add_zero, Fintype.expect_const]
    apply le_trans _ hh
    have hB (i) := C.tally_exact (B i)
    have hZ : C.tallyWeight (fun _ _ c => (Z c).card) =
        ((116 * (𝔼 c, ((Z c).card : ℚ)) : ℚ) : ℝ) := by
      simp [tallyWeight, Fintype.expect_eq_sum_div_card]
      ring
    unfold u
    rw [C.tally_add, C.tally_sum, hZ]
    simp_rw [hB]
    exact_mod_cast hp
  intro π coin σ c S hS T g k H hu hd
  exact False.elim (hcov coin σ c S hS T g k H hu hd)

include hi

theorem label_settles_local (x : D.image M.label) :
    ∃ Y Q u, L.LocalSettles M pre K X P (M.group x.val) Y Q u := by
  have hn : 0 < (M.group x.val).card := by
    obtain ⟨S, hS, hx⟩ := mem_image.mp x.property
    exact card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, hx⟩⟩
  by_cases hc : 2 ≤ (M.group x.val).card
  · exact L.shared_local h M pre K X P hc
  obtain ⟨S, hs⟩ := card_eq_one.mp (show (M.group x.val).card = 1 by omega)
  have hx : S ∈ M.group x.val := by rw [hs]; simp
  obtain ⟨hS, he⟩ := mem_filter.mp hx
  obtain ⟨m, i, A⟩ := L.valid S hS
  obtain ⟨Y, Q, hl, hY, hcov⟩ := A.local_individual h hi K X P (S ∈ pre)
  refine ⟨Y, Q, fun π b σ c => (Y π b σ c).card, ?_, ?_, ?_⟩
  · intro π
    exact (MarkBound.exact_size (A := Y π) (fun σ => (hl π σ).map Finset.card)).relax le_rfl
      (by rw [hs, card_singleton]; norm_num)
  · simp_rw [C.tally_exact]
    rw [hs, sum_singleton]
    by_cases hp : S ∈ pre <;> simpa [budget, hp] using hY
  intro π coin σ c S' hs' T g k H hu hd
  have hs'' := mem_singleton.mp (hs ▸ hs' : S' ∈ ({S} : Finset _))
  subst S'
  obtain ⟨rfl, rfl, hp, hp', ht, hh, hq⟩ := hcov π coin σ c T g k H hu hd
  have hm : (M.group (M.label S)).card = 1 := by rw [he, hs, card_singleton]
  have hen : S ∈ M.eligible pre := by
    simp only [ShortGrouping.eligible, mem_filter]
    exact ⟨hS, hp, hm⟩
  exact ⟨⟨hen, rfl, rfl, ⟨_, _, A, hp'⟩, ht, hh⟩,
    fun z b t J hj w => mem_union_right _ (hq z b t J hj w)⟩

theorem pool_settles_local : ∃ Y Q u, L.LocalSettles M pre K X P D Y Q u := by
  choose Y Q u hl hb hq using L.label_settles_local h hi M pre K X P
  let B := fun π => MarkBuy.pack (C := C) (fun x => Y x π)
  let H := fun π => X.combineOrders (fun x => Q x π)
  refine ⟨B, H, fun π b σ c => ∑ x, u x π b σ c, ?_, ?_, ?_⟩
  · intro π
    refine (MarkBound.pack (fun x => hl x π)).relax le_rfl ?_
    rw [← mul_sum, ← Nat.cast_sum]
    have hc : (∑ x : D.image M.label, (M.group x.val).card) = D.card := by
      rw [sum_coe_sort (D.image M.label) (fun x => (M.group x).card)]
      exact card_eq_sum_card_fiberwise (fun _ hS => mem_image_of_mem M.label hS) |>.symm
    rw [hc]
  · have hh (π) : C.tallyWeight (fun b σ c => ∑ x, u x π b σ c) + X.totalOrders P (H π) ≤
        ∑ x, (C.tallyWeight (u x π) + X.totalOrders P (Q x π)) := by
      rw [C.tally_sum, sum_add_distrib]
      exact add_le_add le_rfl (X.combineOrders_price P _)
    refine (expect_le_expect (s := univ) fun π _ => hh π).trans ?_
    rw [expect_sum_comm]
    refine (sum_le_sum (s := univ) fun x _ => hb x).trans ?_
    change (∑ x ∈ (D.image M.label).attach, ∑ S ∈ M.group x.val, L.budget pre S) ≤ _
    rw [sum_attach _ (fun x => ∑ S ∈ M.group x, L.budget pre S)]
    exact le_of_eq (sum_fiberwise_of_maps_to (fun _ hS => mem_image_of_mem M.label hS) _)
  intro π coin σ c S hS T g k Ht hu hd
  let x : D.image M.label := ⟨M.label S, mem_image_of_mem _ hS⟩
  have hS' : S ∈ M.group x.val := mem_filter.mpr ⟨hS, rfl⟩
  have hr : Y x π coin σ c ⊆ B π coin σ c :=
    subset_biUnion_of_mem (fun i => Y i π coin σ c) (mem_univ x)
  obtain ⟨hr', hp⟩ := hq x π coin σ c S hS' T g k Ht hu (hd.mono_right hr)
  exact ⟨hr', fun z b t J hj w =>
    X.combineOrders_sub (fun i => Q i π) x w z b coin (hp z b t J hj w)⟩

end KLabels
end
end Tuza.ColorPlan
