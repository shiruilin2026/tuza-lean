import Tuza.Draft19Affected

/-! ## Actual simultaneous §19 purchases at sole C requests

A surviving account U backs the light user's basic contacts. At every
affected base we replace the two nominations together with the recipient's
payment. The extra 4.5 saving per coincident tip is kept in the estimate. -/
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

def protectedAt (W : C.MarkBuy) (i : A.senders) :=
  RestrictedPair.Protected (R.A.row (A.sender i)) (R.A.row (A.user i)) (A.receipt i) Y W

theorem swapped (ho : ∀ j, B.single j ∉ E)
    (hh : R.lightHeads X K hi Y Q U)
    {W : C.MarkBuy}
    (hs : ∀ σ c T, R.A.safe (R.A.guard18 h hi) U true σ c T → ¬ Disjoint T (W true σ c)) :
    ∃ (L : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound L u 8 (2 * A.senders.card) ∧
      C.tallyWeight u + 9/2 * A.coincident.card ≤ 263/2 * A.senders.card ∧
      ∀ i, A.protectedAt (fun b σ c => W b σ c ∪ L b σ c) i := by
  have hN (i : A.senders) : (A.pair i).pair.Needs W :=
    keep_second ho hh (A.pair i) (A.priority i)
      (by intro r hr; rw [A.sole] at hr; exact mem_singleton.mp hr) hs
  choose L u hl hu hp using fun i =>
    (A.pair i).pair.purchase Y h hi (A.priority i) W (hN i)
  refine ⟨MarkBuy.pack L,fun b σ c => ∑ i, u i b σ c,?_,?_,?_⟩
  · have ht := MarkBound.pack (N := fun _ => 2) hl
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] at ht
    exact ht
  · have he (i : A.senders) : C.tallyWeight (u i) +
        (if ((P (A.pair i).site).request (A.pair i).slot).a = (A.pair i).pair.y
         then (9/2:ℝ) else 0) ≤ 263/2 := by
      refine (add_le_add (hu i) le_rfl).trans ?_
      split
      · rename_i ht
        rw [ht,Substitution.cost_same]; norm_num
      rename_i ht
      rw [Substitution.cost_fresh ht]; norm_num
    have H := sum_le_sum (s := univ) (fun i _ => he i)
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,Fintype.card_coe,
      nsmul_eq_mul,nsmul_eq_mul,mul_comm _ (9/2 : ℝ),mul_comm _ (263/2 : ℝ)] at H
    rw [C.tally_sum u]
    exact H
  intro i
  rw [protectedAt,user,R.other]
  exact (hp i).mono (fun b σ c => union_subset_union (Subset.refl _)
    (subset_biUnion_of_mem (fun j => L j b σ c) (mem_univ i)))

theorem service {W : C.MarkBuy} (hp : ∀ i, A.protectedAt W i) (i : A.senders)
    (K : C.BlockKit) (b : Bool) (σ : C.B → Fin 3) (c : V → Bool) :
    (∀ k, (R.A.row k).book = A.book i → (R.A.row k).required b c →
      ¬ K.secured b σ c (R.A.row k).contact →
      ¬Disjoint (R.A.row k).contact (W b σ c)) ∧
    (¬ K.secured b σ c (B.request i) → ¬Disjoint (B.request i) (W b σ c)) ∧
    (¬ K.secured b σ c (B.contact i) → ¬Disjoint (B.contact i) (W b σ c)) ∧
    ∀ T p q, C.Incidence (A.receipt i).dest.val T p q →
      ¬ K.secured b σ c T → Disjoint T (W b σ c) →
        b = true ∧ p = Y.first (A.receipt i).dest ∧ C.BasicKey p q ∧
          q ∉ Q (A.receipt i).dest := by
  obtain ⟨hN,hL,hZ,hC⟩ := hp i K b σ c
  refine ⟨?_,?_,?_,?_⟩
  · intro k he hr
    rcases A.only i k he with rfl|rfl
    · exact hN
    rw [Nomination.required,(A.light i).1] at hr
    exact hL hr.2
  · rw [←A.contact]; exact hZ
  · rw [sender,R.first,(B.use_spec h _).1] at hN
    exact hN
  intro T p q I hn hd
  obtain ⟨hb,he,hq,hr⟩ := hC T p q I hn hd
  exact ⟨hb,he,hq,by rw [A.sole,mem_singleton]; exact hr⟩

end Affected

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
