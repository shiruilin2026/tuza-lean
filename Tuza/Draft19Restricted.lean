import Tuza.Draft19Replace

/-! ## §19 restricted transfers together with the full D′ and base budget

The affected set indexes exactly the selected unpaired D′ requests to
sole priority-C recipients. All other unpaired requests retain their
prices. Every D′ incidence in the affected set and all the other users
of the base sheet are dealt with at the same time. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}

namespace Affected
variable (A : R.Affected Y Q)

theorem deducted :
    ((∑ j ∈ B.singlesLeft \ A.senders, R.tariff j : ℚ) : ℝ) +
      43/4 * A.senders.card = ((∑ j ∈ B.singlesLeft, R.tariff j : ℚ) : ℝ) := by
  have hh := sum_sdiff (f := R.tariff) A.unpaired
  have ht : (∑ j ∈ A.senders, R.tariff j) = 43/4 * A.senders.card := by
    rw [sum_congr rfl (g := fun _ => (43/4 : ℚ)) (fun j hj => A.price ⟨j,hj⟩),
      sum_const,nsmul_eq_mul,mul_comm]
  rw [ht] at hh
  rw [←hh,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_ofNat]

set_option maxHeartbeats 1400000 in
theorem restricted {x : C.MarkTally} {d : ℕ} {n : ℝ} (ho : ∀ j, B.single j ∉ E)
    (hh : R.lightHeads X K hi Y Q U)
    (hs : ∀ i j, ((P i).request j).role = .both → ((P i).request j).local18 U)
    (hx : C.MarkBound U x d n) :
    ∃ (W : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound W u (max d 21)
        (n + Fintype.card J + C.release.card + R.assembly.terms + A.senders.card) ∧
      C.tallyWeight u + ((∑ j ∈ B.singlesLeft \ A.senders, R.tariff j : ℚ) : ℝ) +
        13/4 * A.senders.card + 9/2 * A.coincident.card ≤
        C.tallyWeight x + 14 * C.release.card + 86 * (Fintype.card J + (A.senders.card : ℝ)) +
          ((∑ i, (P i).fee : ℚ) : ℝ) ∧
      ∀ b σ c (K : C.BlockKit) T, ¬ K.secured b σ c T → Disjoint T (W b σ c) →
        ¬ R.handled hi U b σ c T ∧
        (∀ i, ¬ (P i).Due T b c) ∧
        (∀ j p q, C.Incidence (B.single j) T p q →
          j ∈ B.singlesLeft \ A.senders ∧ T = B.request j) ∧
        ∀ i p q, C.Incidence (A.receipt i).dest.val T p q →
          b = true ∧ p = Y.first (A.receipt i).dest ∧ C.BasicKey p q ∧
            q ∉ Q (A.receipt i).dest := by
  obtain ⟨V₀,v,hV,hv,hB⟩ := R.prepayments hi ho
  let L : C.MarkBuy := fun b σ c => U b σ c ∪ V₀ b σ c
  have hl : R.lightHeads X K hi Y Q L := by
    intro i j hj a p r hr H hn σ c he
    exact (hh i j hj a p r hr H hn σ c he).imp_left
      fun ha => R.handled_mono hi ha subset_union_left
  have hs' := R.local_guard (Y := L) (fun _ _ => subset_union_left) hs
  obtain ⟨W,u,hw,hu,hp,hc⟩ := A.replacements ho hl hs' (hx.union hV)
  refine ⟨W,u,hw.relax (by omega) le_rfl,?_,?_⟩
  · rw [C.tally_add] at hu
    linarith only [hu,hv,A.deducted]
  intro b σ c K T hn hd
  have hm : ¬ R.handled hi L b σ c T := fun ht => hc b σ c K T hn ht hd
  refine ⟨fun ha => hm (R.handled_mono hi ha subset_union_left),?_,?_,?_⟩
  · rintro i ⟨j,rfl,hj⟩
    apply hm
    refine .inr (.inl ⟨.inr ⟨i,j⟩,?_⟩)
    rw [R.other]
    exact ⟨rfl,hj⟩
  · intro j p q I
    obtain ⟨hj,he⟩ := (hB K b σ c j T p q I hn).resolve_left
      (fun ht => hm (R.handled_mono hi ht subset_union_right))
    refine ⟨mem_sdiff.mpr ⟨hj,?_⟩,he⟩
    intro ha
    subst T
    exact (A.service hp ⟨j,ha⟩ K b σ c).2.1 hn hd
  intro i p q I
  exact (A.service hp i K b σ c).2.2.2 T p q I hn hd

end Affected

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
