import Tuza.Close18Account

/-! # Late users retain the original register and fund the higher request tariff -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut RegularIndex
namespace WeakBatch
variable {K : C.BlockKit} {B : WeakBatch K} {h : IsOptimal (triangles G) F}
    {E : C.PrimeBatch J} {ι : Type*} [Fintype ι] {N : ι → C.Nomination}
    {A : C.TicketSheet (B.Line J ι)} {I : Type*} [Fintype I]

namespace RestrictedCohort
variable {S : B.Schema h E N A} (H : RestrictedCohort S I)

def switchSet := univ.filter fun i : H.bad => A.rangeAt (H.sender i).book .late = ∅

def withdrawn := H.switchSet.image fun i => (H.sender i).book

def rerouted := H.switchSet.image fun i => (H.receipt i).dest

theorem first_only (i : H.bad) :
    A.rangeAt (H.sender i).book .prime = {(H.sender i).a} := by
  ext x
  rw [A.belongs,mem_singleton]
  constructor
  · rintro ⟨j,hb,hr,rfl⟩
    obtain ⟨k,rfl⟩ := S.all_primes j (mem_filter.mpr ⟨mem_univ _,hr⟩)
    rw [S.prime] at hb ⊢
    rw [← (H.flagged i).2.2.1 k hb.symm]
    rfl
  rintro rfl
  exact ⟨B.loc ι i.val,by rw [S.prime];rfl,by rw [S.prime,E.row_prime],by rw [S.prime];rfl⟩

theorem not_paired (i : H.bad) :
    (H.sender i).a ∉ A.pairedAt (H.sender i).book := by
  intro hg
  obtain ⟨j,hb,hp,ha⟩ := (A.paired _).mp hg
  let k := B.loc ι i.val.val
  have hh : A.row k = H.sender i := S.prime _
  obtain rfl := A.at_pair j h.feasible (k := k) (by rw [hh];exact hb) (by rw [hh];exact ha)
  rw [hh] at hp
  exact (mem_filter.mp i.val.property).2 ((E.row_paired h i.val).mp hp)

theorem reserve_bad (i : H.bad) :
    A.reserveRate h.feasible (H.sender i).book = 43 / 4 := by
  let P := A.portfolio h.feasible A.plain (H.sender i).book
  have he : P.I = {(H.sender i).a} := H.first_only i
  have hn : (H.sender i).a ∉ P.paired := H.not_paired i
  have hm : ¬P.pairedMode := fun hp => hn (hp.2.2.2.2 (by simp [he]))
  have hL : P.L = ∅ := A.noneBoth S.fixed _
  have hM : P.M.card = 0 := (H.flagged i).2.2.2.1
  have hB : P.B.card = 1 := (H.flagged i).2.2.2.2
  change (∑ a ∈ P.I, P.requestRate a) = _
  simp [he,TicketPortfolio.requestRate,hm,hn,Credits.singleAllowance,hL,hM,hB]

theorem gross_bad (i : H.bad) :
    14 + (A.portfolio h.feasible A.plain (H.sender i).book).gross =
      195 / 4 + 14 * (A.rangeAt (H.sender i).book .late).card := by
  simp only [TicketPortfolio.gross,TicketPortfolio.contribution,Credits.C,TicketSheet.portfolio,
    A.noneBoth S.fixed _,(H.flagged i).2.2.2.1,(H.flagged i).2.2.2.2,H.first_only i,
    card_singleton,card_empty,Nat.cast_zero,Nat.cast_one]
  ring

theorem late_price (i : H.bad) (hi : i ∉ H.switchSet) :
    let P := A.portfolio h.feasible A.plain (H.sender i).book
    P.outlay + A.reserveRate h.feasible (H.sender i).book + 5/4 ≤ 14 + P.gross := by
  let P := A.portfolio h.feasible A.plain (H.sender i).book
  have hz : P.Z.Nonempty := nonempty_iff_ne_empty.mpr
    (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩))
  have hm : ¬P.pairedMode := fun hp => hp.2.1 hz
  have hl : ¬P.rebate := fun hp => hp.2.1 hz
  have hd : P.localDebit = 0 := by simp [TicketPortfolio.localDebit,hm,hl]
  have he : P.I = {(H.sender i).a} := H.first_only i
  have ha : P.allowance = 29/2 := by simp [TicketPortfolio.allowance,hz,he]
  change P.outlay + _ + _ ≤ 14 + P.gross
  linarith only [hd,ha,P.receipt,P.budget h,H.reserve_bad i]

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan

