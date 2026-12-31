import Tuza.Draft19Sole
/-! ## Cancel the affected books before charging the mixed register -/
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
variable (D : R.A.Reserve)
open Credits (bit)

def canceled := univ.image A.book
def other := univ \ A.canceled

theorem count : A.canceled.card = A.senders.card := by
  rw [canceled,card_image_of_injective _ A.bases,card_univ,Fintype.card_coe]

theorem available (i : A.senders) :
    let N := R.A.portfolio h.feasible D (A.book i)
    (∑ a ∈ N.I, N.rate18 a) = 43/4 ∧ 14 + N.gross = 195/4 := by
  have hh : A.sender i ∈ R.A.unpairedRows := by
    rw [R.remaining]
    exact mem_image.mpr ⟨⟨i.val,(A.pair i).outer⟩,
      mem_filter.mpr ⟨mem_univ _,A.unpaired i.property⟩,rfl⟩
  have he : R.A.rangeAt (A.book i) .prime = {(R.A.row (A.sender i)).a} :=
    by
      obtain ⟨a,ha⟩ := card_eq_one.mp (A.paid i).1
      have hb : (R.A.row (A.sender i)).a ∈ R.A.rangeAt (A.book i) .prime :=
        (R.A.belongs _).mpr ⟨A.sender i,rfl,A.prime i,rfl⟩
      rw [ha,mem_singleton] at hb
      rw [ha,hb]
  dsimp only
  constructor
  · change (∑ a ∈ R.A.rangeAt (A.book i) .prime, _) = _
    rw [he,sum_singleton]
    change R.A.rate18 h.feasible D (A.sender i) = _
    rw [R.A.unpaired18 h.feasible D hh,TicketSheet.tariff18]
    exact ite_eq_left (A.paid i)
  obtain ⟨hp,hz,hb,hh,hl⟩ := A.paid i
  norm_num [TicketPortfolio.gross,TicketPortfolio.contribution,Credits.C,TicketSheet.portfolio,
    hp,hz,hb,hh,hl]

def net (i : C.release) := (R.A.portfolio h.feasible D i).outlay -
    72 * Tickets.mass (R.A.portfolio h.feasible D i).switch

theorem cap :
    (∑ i ∈ A.other, net D i) + (∑ j ∈ R.A.pairedRows, R.A.requestRate h.feasible D j) +
      (∑ j ∈ R.A.unpairedRows, R.A.tariff18 j) + 38 * A.senders.card ≤
      14 * C.release.card + ∑ j, (R.A.row j).role.rate := by
  have hh (i : C.release) :
      (if i ∉ A.canceled then net D i else 0) +
        (∑ a ∈ (R.A.portfolio h.feasible D i).I, (R.A.portfolio h.feasible D i).rate18 a) +
        (if i ∈ A.canceled then 38 else 0) ≤ 14 + (R.A.portfolio h.feasible D i).gross := by
    by_cases he : i ∈ A.canceled
    · rw [ite_eq_right (not_not.mpr he),ite_eq_left he]
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      rw [(A.available D i).1,(A.available D i).2]; norm_num
    rw [ite_eq_left he,ite_eq_right he,add_zero]
    exact (R.A.portfolio h.feasible D i).base18 h
  have hg : (∑ i, (R.A.portfolio h.feasible D i).gross) = ∑ j, (R.A.row j).role.rate :=
    R.A.rate_sum h.feasible D
  have ht := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
    R.A.sum18 h.feasible D,hg,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,card_univ,Fintype.card_coe,A.count,nsmul_eq_mul,nsmul_eq_mul] at ht
  have he : univ.filter (fun i => i ∉ A.canceled) = A.other := by ext; simp [other]
  rw [he] at ht
  linarith only [ht]

theorem switch_ok {i : C.release} {c : V → Bool}
    (hs : (R.A.portfolio h.feasible D i).switch c) : i ∈ A.other := by
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  exact one_ne_zero (((A.paid i).1).symm.trans (card_eq_zero.mpr hs.1.2.2.1))

end Affected

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
