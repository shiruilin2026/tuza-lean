import Tuza.SharedTicketsSites

/-! # Charging the §20 light batch to the same mixed ticket account

External payments and the batch may use a common order. The formula for
the local upper count is charged at its expectation even if there are
duplicate purchases in different lists. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K)
    (A : C.TicketSheet (J ⊕ B.lights)) (U : A.Reserve) (X : Order V → C.MarkBuy)
    (hl : ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light)
    (hd : A.Separate) (hx : ∀ π, A.ready U (X π))
    (π : Order V) (σ : C.B → Fin 3) (c : V → Bool)


def own (π : Order V) : C.MarkBuy := fun b σ c => if b then B.heads π c else B.tails c σ

def shared (h : IsOptimal (triangles G) F) (A : C.TicketSheet (J ⊕ B.lights))
    (U : A.Reserve) (X : Order V → C.MarkBuy) (π : Order V) : C.MarkBuy :=
  fun b σ c => A.finish h U (X π) b σ c ∪ B.own π b σ c

theorem own_mean : (𝔼 π, markBill (C := C) (B.own π)) = B.outlay := by
  simp only [markBill,own,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,
    expect_add_distrib,← mul_expect,outlay]

include h

theorem contains (b : Bool) :
    A.finish h U (X π) b σ c ⊆ B.shared h A U X π b σ c := subset_union_left

theorem shared_tail (i : B.sites) {e k : Sym2 V} (I : C.Incidence i.val T e k)
    (hn : ¬C.Dispensable i.val T) (hu : ¬K.secured false σ c T) :
    ¬Disjoint T (B.shared h A U X π false σ c) :=
  fun hdis => B.tail_hit c σ i I hn hu (hdis.mono_right subset_union_right)

include hl in
theorem shared_head (i : B.sites) {e k : Sym2 V} (I : C.Incidence i.val T e k)
    (hn : e = B.edge i → C.BasicKey e k → B.duty i π T k) (hu : ¬K.secured true σ c T) :
    ¬Disjoint T (B.shared h A U X π true σ c) := by
  have hL : ∀ W ∈ B.lights, (A.register h.feasible U).HasLight W := by
    intro W hW
    let j : B.lights := ⟨W,hW⟩
    change (A.register h.feasible U).HasLight j.val
    rw [← (hl j).1]
    exact A.light (.inr j) h.feasible U (hl j).2
  intro hdis
  exact B.head_hit π c σ _ hL h.feasible i I hn hu
    (hdis.mono_right (union_subset subset_union_right
      ((A.keeps h U (X π) true σ c).trans subset_union_left)))

include hd hx in
theorem shared_local {d : ℕ} {p : ℝ} {u : (V → Bool) → ℝ}
    (hu : Cut.Counts d p (X π true σ) u) :
    Cut.Counts (max d 19) (p + C.release.card + packingNumber G)
      (B.shared h A U X π true σ)
      (fun c => u c + ((A.register h.feasible U).increase c : ℝ) + (B.heads π c).card) := by
  have hh : Cut.Counts 9 (packingNumber G) (B.heads π) (fun c => (B.heads π c).card) :=
    ⟨fun _ => le_rfl,B.heads_integer h π⟩
  exact ((A.local_count h U (X π) hd (hx π) hu).union hh).relax
    (max_le le_rfl ((by decide : 9 ≤ 19).trans (le_max_right _ _))) le_rfl

include hl in
theorem net_receipt :
    B.outlay + (A.register h.feasible U).netCost +
      (A.register h.feasible U).individuals + (A.register h.feasible U).allowance ≤
        (∑ i, B.price i) + 14 * C.release.card + ∑ j, (A.row (.inl j)).role.rate := by
  have hh := (A.register h.feasible U).net_budget h
  rw [A.rate_sum h.feasible U,Fintype.sum_sum_type] at hh
  have hL : (∑ i, (A.row (.inr i)).role.rate) = 27/4 * B.lights.card := by
    simp only [fun i => (hl i).2,TicketRole.rate,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    ring
  linarith only [hh,hL,B.budget]

include hl hd hx in
theorem shared_budget :
    (𝔼 π, markBill (C := C) (B.shared h A U X π)) +
      (A.register h.feasible U).individuals + (A.register h.feasible U).allowance ≤
      (𝔼 π, markBill (C := C) (X π)) + (∑ i, B.price i) +
        14 * C.release.card + ∑ j, (A.row (.inl j)).role.rate := by
  have hh (π : Order V) : markBill (C := C) (B.shared h A U X π) ≤
      markBill (C := C) (X π) + (A.register h.feasible U).netCost +
        markBill (C := C) (B.own π) :=
    (MarkBuy.union_bound (A.finish h U (X π)) (B.own π)).trans
      (add_le_add (A.net_bound h U (X π) hd (hx π)) le_rfl)
  have hm := expect_le_expect (s := univ) fun π _ => hh π
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,B.own_mean] at hm
  linarith only [hm,B.net_receipt h A U hl]

end WeakBatch


end
end Tuza.ColorPlan

