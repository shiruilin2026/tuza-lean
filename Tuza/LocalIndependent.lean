import Tuza.LocalTeamEstimate
import Tuza.IndependentTeam

/-! # Localizing the independent lists after the simultaneous scarce team -/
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


include h

theorem ShortDuo.no_exterior_named (D : C.ShortDuo S e f g r s)
    (ho : ∀ p ∈ S, ∀ a, ¬ C.ExteriorOption p a) :
    ∃ U, C.NamedHeads S U ∧ U.card ≤ 3 := by
  obtain ⟨U, hu, hc⟩ := D.named h
  have he (p) (hp : p ∈ S) : C.exteriorOptions p = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun a ha => ho p hp a (C.mem_exteriorOptions.mp ha)
  rw [he _ D.left, he _ D.right, he _ D.third] at hc
  exact ⟨U, hu, by simp at hc; omega⟩

theorem IndependentList.named (A : C.IndependentList S) :
    ∃ U, C.NamedHeads S U ∧ U.card ≤ 3 := by
  cases A with
  | three A hf hg ht hn => exact A.named h hf hg ht hn
  | spoke D hb he hs => exact D.spoke_named h hb he hs
  | empty D _ ho => exact D.no_exterior_named h ho
  | common D ho => exact D.no_exterior_named h ho

omit h in
theorem SelfPaid.on_list {K : C.BlockKit} {U : Finset (Edges V)} {q : ℝ} {d : ℕ}
    (H : SelfPaid K S q) (ha : C.NamedHeads S U) (hu : U.card * 3 ≤ d) :
    ∃ B : C.MarkBuy, (∀ σ, Cut.Reads d (B true σ)) ∧ (markBill (C := C) B : ℝ) ≤ q ∧
      ∀ b σ c T e k, C.Incidence S T e k → ¬C.Dispensable S T → ¬K.secured b σ c T →
        ¬Disjoint T (B b σ c) := by
  obtain ⟨Y, hp, hh⟩ := H
  choose M hM hm using fun σ => (trace_local G U).cheapest (Y true σ)
  let B : C.MarkBuy := fun b σ => if b then M σ else Y false σ
  refine ⟨B, fun σ => (hM σ).mono hu, ?_, ?_⟩
  · refine le_trans (Rat.cast_le.mpr ?_) hp
    exact add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun c _ =>
      expect_le_expect fun σ _ => Nat.cast_le.mpr (hm σ c).1) (by norm_num)) le_rfl
  intro b σ c T e k I hd hn
  cases b
  · exact hh false σ c T e k I hd hn
  obtain ⟨t, ht, heq⟩ := (hm σ c).2
  have hs := trace_secured I.1 (ha K σ c T e k I hn) ht K σ
  change ¬Disjoint T (M σ c)
  rw [heq]
  exact hh true σ t T e k I hd (fun h => hn (hs.mp h))

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans) (K : C.BlockKit)
include hi

theorem independent_team_local : X.LocalTeam K P X.independentSites (fun _ _ _ _ => False)
    (86 * X.independentSites.card) 9 X.independentSites.card := by
  classical
  have aux (S : X.independentSites) :
      ∃ B : C.MarkBuy, (∀ σ, Cut.Reads 9 (B true σ)) ∧ (markBill (C := C) B : ℝ) ≤ 86 ∧
      ∀ b σ c T e k, C.Incidence S.val T e k → ¬C.Dispensable S.val T → ¬K.secured b σ c T →
        ¬Disjoint T (B b σ c) := by
    obtain ⟨S, hs⟩ := S
    obtain ⟨hs, hI⟩ := mem_filter.mp hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    obtain ⟨U, hu, hc⟩ := hI.named h
    exact (X.pay_independent h hi K hI).on_list hu (by omega)
  choose Y hl hp hc using aux
  have H := MarkBound.pack (fun i => MarkBound.exact_size (A := Y i)
    (fun σ => (hl i σ).map Finset.card))
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, mul_one] at H
  refine ⟨_, X.noRequests, _, H, ?_, ?_⟩
  · rw [X.no_orders, add_zero, C.tally_sum]
    simp_rw [C.tally_exact]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => hp i)
  intro b σ c S hs T e k I hd hn hdis
  exact False.elim (hc ⟨S, hs⟩ b σ c T e k I hd hn
    (hdis.mono_right (subset_biUnion_of_mem (fun i => Y i b σ c)
      (mem_univ (⟨S, hs⟩ : X.independentSites)))))

theorem combined_team_local [Nonempty V] :
    X.LocalTeam K P X.paidSitesAll (fun S e f r => mainLaw C S e f r ∨ False)
      (169/2 * X.fanMembers.card + (86 * C.scarceSites.card + 14 * C.release.card +
        86 * X.shortMembers.card) + 86 * X.independentSites.card)
      19 (packingNumber G + 2 * X.paidSitesAll.card) := by
  have hh := X.union_team_local h P K (X.main_group_local h hi P K)
    (X.independent_team_local h hi P K) (fun _ _ _ _ _ _ _ h => h)
  refine hh.relax le_rfl (by decide) ?_
  rw [X.all_card, Nat.cast_add]
  linarith only [X.main_team_terms, Nat.cast_nonneg (α := ℝ) X.independentSites.card]

end RegularIndex
end
end Tuza.ColorPlan
