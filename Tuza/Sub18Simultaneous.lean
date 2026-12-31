import Tuza.Sub18Cohort

/-! # A simultaneous purchase on every overdrawn C4 account -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


theorem RestrictedPair.Protected.mono {N L : C.Nomination} {Z : C.Short19Request}
    {Y : C.ScarceTable} {U W : C.MarkBuy} (hp : RestrictedPair.Protected N L Z Y U)
    (hu : ∀ b σ c, U b σ c ⊆ W b σ c) :
    RestrictedPair.Protected N L Z Y W := by
  intro K b σ c
  obtain ⟨hN,hL,hZ,hR⟩ := hp K b σ c
  exact ⟨fun hn hd => hN hn (hd.mono_right (hu b σ c)),
    fun hb hn hd => hL hb hn (hd.mono_right (hu b σ c)),
    fun hn hd => hZ hn (hd.mono_right (hu b σ c)),
    fun T e k I hn hd => hR T e k I hn (hd.mono_right (hu b σ c))⟩

open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} {B : WeakBatch K} {h : IsOptimal (triangles G) F}
    {E : C.PrimeBatch J} {ι : Type*} [Fintype ι] {N : ι → C.Nomination}
    {A : C.TicketSheet (B.Line J ι)} {I : Type*} [Fintype I]

namespace RestrictedCohort
variable {S : B.Schema h E N A} (H : RestrictedCohort S I)

def rate (i : H.bad) := 80 + Substitution.cost (H.light i).a (H.pair i).y

def due : ℝ := ∑ i : H.bad, H.rate i

def support (U : C.MarkBuy) : Prop :=
  ∀ i : H.bad, (H.light i).a = (H.pair i).y → RestrictedPair.LightService K U (H.light i)

def served (U : C.MarkBuy) : Prop :=
  ∀ i : H.bad, RestrictedPair.Protected (H.sender i) (H.light i) (H.receipt i) H.Y U

theorem cap :
    H.due ≤ (14 + 28 + 27/4 + 86 - 13/4 : ℝ) * H.bad.card := by
  have hh := sum_le_sum (s := univ) fun (i : H.bad) _ =>
    RestrictedPair.saving_cap (H.light i).a (H.pair i).y
  simpa only [due,rate,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
    mul_comm (H.bad.card : ℝ)] using hh

theorem service (hi : C.DistinctInputs) (U : C.MarkBuy) (hs : H.support U) :
    ∃ (W : C.MarkBuy) (t : C.MarkTally),
      C.MarkBound W t 8 (2 * H.bad.card) ∧
      C.tallyWeight t ≤ H.due ∧
      H.served (fun b σ c => U b σ c ∪ W b σ c) := by
  have hu (i) : (H.pair i).Needs U := fun he =>
    (H.pair i).from_light h U (hs i he) he
  choose W t hb hp hh using fun i =>
    (H.pair i).purchase H.Y h hi (H.flagged i).1 U (hu i)
  refine ⟨MarkBuy.pack W,fun b σ c => ∑ i, t i b σ c,?_,?_,?_⟩
  · have ht := MarkBound.pack (N := fun _ => 2) hb
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm] at ht
    exact ht
  · rw [C.tally_sum t]
    exact sum_le_sum fun i _ => hp i
  intro i
  apply (hh i).mono
  exact fun b σ c => union_subset_union (Subset.refl _)
    (subset_biUnion_of_mem (fun i => W i b σ c) (mem_univ i))

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan

