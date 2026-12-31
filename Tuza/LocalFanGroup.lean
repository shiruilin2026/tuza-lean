import Tuza.LocalHeadGroup

/-! # Pooled Y payments with the capped test on every long edge -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Edges V}
  {e f r : Sym2 V} (X : C.RegularIndex) {p q n m : ℝ} {d a : ℕ}
  {i j : Fin (singleCount F)} {U W : Finset (Fin (singleCount F))}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (P : X.Plans) (K : C.BlockKit) {D E : Finset (Edges V)} {L M : GroupLaw V}
variable (long : Edges V → Sym2 V) (incoming : Edges V → Edges V)
include h hi

theorem atY_local (hm : C.AtY S (long S))
    (ht : ∀ f ∈ incoming S, ∃ U t, C.PriorityJoin S U (long S) f t) :
    ∃ (Y : C.MarkBuy) (Q : X.Orders) (u : C.MarkTally),
      C.MarkBound Y u 12 1 ∧ C.tallyWeight u + X.totalOrders P Q ≤ 169/2 + 9 * (incoming S).card ∧
      ∀ coin σ c T e k, C.Incidence S T e k → ¬K.secured coin σ c T →
        Disjoint T (Y coin σ c) →
        e = long S ∧ coin = true ∧
          (∃ U g t, C.PriorityJoin S U e g t ∧ T = {e, g, t} ∧ g ∉ incoming S) ∧
          ∀ z g t, C.PriorityJoin S (X.single z) e g t → ∀ w, e ∈ (Q w z g).active coin := by
  classical
  have hd : C.Tests (long S) (incoming S) := by
    intro f hf
    obtain ⟨_, _, J⟩ := ht f hf
    exact ⟨C.single_edge_blue h.feasible J.right J.second, _, .inl J.outer, J.contact⟩
  obtain ⟨o, x, y, u, i, j, he, hl, L, B, hij⟩ := hm
  rw [hl] at hd ⊢
  subst S
  let R := incoming (tri o x y)
  let Y : C.MarkBuy := fun coin _ => buyY o x y u true R coin
  refine ⟨Y, X.headOrders (tri o x y) s(x, y)
    (X.outerNeighbors (tri o x y) s(x, y)) h.feasible, _, MarkBound.exact_size
    (fun _ => (buyY_local hd).map Finset.card), ?_, ?_⟩
  · rw [C.tally_exact]
    have hp := B.ledger_Y h hi hij X P hd true
    norm_num [routine] at hp
    exact hp
  intro coin σ c T e k H hu hd
  obtain ⟨rfl, rfl, hU⟩ := B.missed_Y h L H hu hd
  refine ⟨rfl, rfl, hU, ?_⟩
  intro z g t J w
  have hz : z ∈ X.outerNeighbors (tri o x y) s(x, y) :=
    mem_filter.mpr ⟨mem_univ _, _, _, J⟩
  rw [headOrders, dite_eq_left ⟨hz, t, J.common h.feasible⟩]
  exact mem_union_right _ (mem_singleton_self _)

theorem pay_Y_local (hm : ∀ S ∈ D, C.AtY S (long S))
    (ht : ∀ S ∈ D, ∀ f ∈ incoming S, ∃ U t, C.PriorityJoin S U (long S) f t) :
    ∃ (A : C.MarkBuy) (Q : X.Orders) (u : C.MarkTally), C.MarkBound A u 12 D.card ∧
      C.tallyWeight u + X.totalOrders P Q ≤
        (169/2) * D.card + 9 * (∑ S ∈ D, (incoming S).card : ℕ) ∧
      ∀ coin σ c, ∀ S ∈ D, ∀ T e k, C.Incidence S T e k → ¬K.secured coin σ c T →
        Disjoint T (A coin σ c) →
        e = long S ∧ coin = true ∧
          (∃ U g t, C.PriorityJoin S U e g t ∧ T = {e, g, t} ∧ g ∉ incoming S) ∧
          ∀ z g t, C.PriorityJoin S (X.single z) e g t → ∀ w, e ∈ (Q w z g).active coin := by
  choose Y Q u hl hp hc using fun S : D =>
    X.atY_local h hi P K long incoming (hm _ S.property) (ht _ S.property)
  refine ⟨MarkBuy.pack Y, X.combineOrders Q, fun b σ c => ∑ i, u i b σ c, ?_, ?_, ?_⟩
  · simpa using MarkBound.pack hl
  · have hs := sum_le_sum (s := univ) fun S _ => hp S
    rw [sum_add_distrib] at hs
    rw [C.tally_sum]
    refine (add_le_add le_rfl (X.combineOrders_price P Q)).trans (hs.trans ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum]
    simp only [card_univ, Fintype.card_coe]
    rw [sum_coe_sort D (fun S => (incoming S).card), mul_comm (169/2 : ℝ)]
  intro coin σ c S hS T e k I hu hd
  let i : D := ⟨S, hS⟩
  have hs : Y i coin σ c ⊆ MarkBuy.pack Y coin σ c :=
    subset_biUnion_of_mem (fun j => Y j coin σ c) (mem_univ i)
  obtain ⟨he, hb, hg, hq⟩ := hc i coin σ c T e k I hu (hd.mono_right hs)
  exact ⟨he, hb, hg, fun z g t J w => X.combineOrders_sub Q i w z g coin (hq z g t J w)⟩

theorem fan_group_local (H : ∀ S ∈ D, C.AtY S (long S)) :
    X.LocalHeadGroup K P D (fanLaw C) (169/2 * D.card) 12 D.card := by
  obtain ⟨A, Q, u, hl, ha, hc⟩ := X.pay_Y_local h hi P K long (fun _ => ∅) H (by simp)
  refine ⟨A, Q, u, hl, by simpa using ha, ?_⟩
  intro b σ c S hs T e k I hn hd
  obtain ⟨he, rfl, ⟨U, f, r, J, rfl, _⟩, hq⟩ := hc b σ c S hs T e k I hn hd
  have hY : C.AtY S e := he.symm ▸ H S hs
  refine ⟨rfl, U, f, r, J, rfl, hY, ?_, (hY.restrictions h hi J).1, ?_⟩
  · intro hu
    obtain ⟨hf, _⟩ := hc true σ c U hu _ f r (partner J h.feasible) hn hd
    have hz : C.AtY U f := hf.symm ▸ H U hu
    exact hY.no_common h J hz.faces
  intro z hz
  subst U
  exact hq z f r J

end
end Tuza.ColorPlan.RegularIndex
