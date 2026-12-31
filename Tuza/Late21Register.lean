import Tuza.Late21Pool
import Tuza.Joint18Finish

/-! # Execution of a mixed G/Z account on the common register

Additional nominations can come from arbitrary other sites. The per-base
budget is assessed just once even when these use the very same base as
one or several G sites. All coverage conclusions concern graph edges. -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace LatePair
variable {E : Finset (Edges V)} {J : Type*} [Fintype J]
    (N : J → C.Nomination)
    (hn : Function.Injective (fun j => (N j).contact))
    (ho : ∀ j, ∀ S ∈ E, (N j).demand ∉ S)
    (hf : ∀ j, (N j).role ≠ .both ∧ ((N j).role = .prime → (N j).paired = false))

include h

theorem keep_original (A : C.TicketSheet J) (H : A.Unpaired) (Y : C.MarkBuy)
    (ht : ¬ Disjoint T (Y b σ c)) : ¬ Disjoint T (A.finish h A.plain Y b σ c) := by
  apply A.retained h A.plain Y
  cases b
  · exact ht
  obtain ⟨e,he,hm⟩ := not_disjoint_iff.mp ht
  exact ⟨e,he,hm,fun j hj _ => False.elim (H.1 j hj.1)⟩

include hn ho hf in
theorem Account.settle (U : Account C E) :
    ∃ (Y : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound Y u 19 (3/2 * E.card + C.release.card) ∧
      C.tallyWeight u ≤ 86 * E.card + 14 * C.release.card + ((∑ j, (N j).role.rate : ℚ) : ℝ) ∧
      (∀ (K : C.BlockKit) b σ c, ∀ S ∈ E, ∀ T f k, C.Incidence S T f k →
        ¬ K.secured b σ c T → ¬ Disjoint T (Y b σ c)) ∧
      ∀ j b σ c, (N j).required b c → ¬ Disjoint (N j).contact (Y b σ c) := by
  obtain ⟨P,Y,u,hP,hY,hu,hcov⟩ := U
  let M := Sum.elim (TicketSite.row P) N
  have cross (i : TicketSite.Slots P) (j : J) :
      (TicketSite.row P i).contact ≠ (N j).contact := by
    intro he
    have hh := (N j).own_demand h.feasible (P i.1).single ((P i.1).demand i.2)
      (he ▸ (TicketSite.row P i).mem_demand)
    exact ho j _ i.1.property (hh ▸ (P i.1).demand i.2)
  have hM : Function.Injective (fun j => (M j).contact) := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (TicketSite.distinct P h.feasible he)
    · exact (cross i j he).elim
    · exact (cross j i he.symm).elim
    exact congrArg Sum.inr (hn he)
  obtain ⟨A,hA⟩ := TicketSheet.make h.feasible M hM
  have H : A.Unpaired := by
    rw [TicketSheet.Unpaired,hA]
    constructor
    · rintro (i|j)
      · simp [M,TicketSite.row,(hP i.1 i.2).1]
      exact (hf j).1
    rintro (i|j)
    · exact fun _ => (hP i.1 i.2).2
    exact (hf j).2
  have hit (i) (b σ c) (hr : (M i).required b c) :
      ¬ Disjoint (M i).contact (A.finish h A.plain Y b σ c) := by
    rw [← hA] at hr ⊢
    exact A.requested h i A.plain Y σ hr (H.none_alone h.feasible i)
  refine ⟨_,_,A.finish_mark_bound A.plain h H.separate (H.ready Y) hY,?_,?_,
    fun j b σ c => hit (.inr j) b σ c⟩
  · rw [C.tally_add,A.increment_mean]
    have hb := (A.register h.feasible A.plain).net_budget h
    rw [H.zero h.feasible,add_zero,A.rate_sum h.feasible A.plain,hA,Fintype.sum_sum_type] at hb
    have hr := (le_add_of_nonneg_right
      (A.register h.feasible A.plain).allowance_nonneg).trans hb
    have ht : ((A.register h.feasible A.plain).netCost : ℝ) ≤
        14 * C.release.card + (((∑ i, (P i).fee : ℚ) : ℝ) + ((∑ j, (N j).role.rate : ℚ) : ℝ)) := by
      simp only [M,Sum.elim_inl,Sum.elim_inr,TicketSite.charge] at hr
      exact_mod_cast hr
    linarith only [hu,ht]
  intro K b σ c S hS T f k I hn
  by_cases hd : Disjoint T (Y b σ c)
  · obtain ⟨j,rfl,hr⟩ := hcov K b σ c ⟨S,hS⟩ T f k I hn hd
    exact hit (.inl ⟨⟨S,hS⟩,j⟩) b σ c hr
  exact keep_original h A H Y hd

theorem Account.standalone (U : Account C E) :
    ∃ (Y : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound Y u 19 (3/2 * E.card + C.release.card) ∧
      C.tallyWeight u ≤ 86 * E.card + 14 * C.release.card ∧
      ∀ (K : C.BlockKit) b σ c, ∀ S ∈ E, ∀ T f k, C.Incidence S T f k →
        ¬ K.secured b σ c T → ¬ Disjoint T (Y b σ c) := by
  obtain ⟨Y,u,hY,hu,hh,_⟩ := U.settle h (fun j : Empty => j.elim)
    (fun i => i.elim) (fun j => j.elim) (fun j => j.elim)
  exact ⟨Y,u,hY,by simpa using hu,hh⟩

end LatePair
end
end Tuza.ColorPlan
