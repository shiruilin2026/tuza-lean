import Tuza.Joint18Finish

/-! # An integral joint bill after all paired requests on the sheet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
variable {A : C.TicketSheet J} (U : A.Reserve) (h : IsOptimal (triangles G) F)
    {ι : Type*} [Fintype ι] {X : C.MarkBuy} {x : C.MarkTally}
    {d : ℕ} {n : ℝ} {K : C.BlockKit} {σ : C.B → Fin 3}

namespace Pairing
variable (P : A.Pairing ι)

theorem paired_balance {Y : C.JointBill} (hy : P.GroupPaid h.feasible U Y) :
    (A.register h.feasible U).netCost + Y.price + (∑ j ∈ A.unpairedRows, A.unpairedRate j)
      ≤ 14 * C.release.card + ∑ j, (A.row j).role.rate := by
  have hb := (A.register h.feasible U).net_budget h
  rw [A.rate_sum h.feasible U] at hb
  linarith only [hb,hy.price,A.row_cap h.feasible U]

/-- One 14-unit allowance per released base, with all D′ base contacts
covered and the full unpaired tariff left over. Supplied X contains
the pre-existing purchases, including any short demands which can
trigger a reciprocal substitution. -/
theorem pay (hd : A.Separate) (hx : A.ready U X) (hl : C.MarkBound X x d n) :
    ∃ (Y : C.MarkBuy) (t : C.MarkTally),
      C.MarkBound Y t (max d 21) (n + C.release.card + 3 * Fintype.card ι) ∧
      C.tallyWeight t + ((∑ j ∈ A.unpairedRows, A.unpairedRate j : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + ((∑ j, (A.row j).role.rate : ℚ) : ℝ) ∧
      (∀ b σ c, A.finish h U X b σ c ⊆ Y b σ c) ∧
      (∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (P.request i) →
        ¬Disjoint (P.request i) (Y b σ c)) ∧
      ∀ (K : C.BlockKit) b σ c, ∀ j ∈ A.primes, ¬K.secured b σ c (A.row j).contact →
        ¬Disjoint (A.row j).contact (Y b σ c) := by
  obtain ⟨B,hB⟩ := P.grouped U h
  obtain ⟨t,ht,ht'⟩ := A.finish_with_bill U h hd hx hl B
  refine ⟨_,t,ht.relax le_rfl (add_le_add le_rfl ?_),?_,fun _ _ _ => subset_union_left,?_,?_⟩
  · exact_mod_cast hB.terms
  · have hb := (Rat.cast_le (K := ℝ)).mpr (P.paired_balance U h hB)
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] at hb
    linarith only [hb,ht']
  · intro K b σ c i hn hg
    exact hB.request i b σ c (P.joint_of_missed h.feasible i hn) (hg.mono_right subset_union_right)
  intro K b σ c j hj hn hg
  exact hB.active j hj b σ c ((A.row j).activated h.feasible hn)
    (hg.mono_right (union_subset_union (A.keeps h U X b σ c) (Subset.refl _)))

end Pairing
end TicketSheet

end
end Tuza.ColorPlan

