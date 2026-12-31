import Tuza.Sub18Simultaneous

/-! # Every affected light, D′ contact and C4 duty is served by the joint bill -/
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

variable {U : C.MarkBuy} (hs : H.served U) (i : H.bad)
    {σ : C.B → Fin 3} {T : Edges V} {e k : Sym2 V}

theorem label (hk : k ∈ ScarceTable.labels19 H.inbox (H.receipt i).dest) :
    k = (H.receipt i).red := by
  have hh := (H.flagged i).2.1
  exact card_le_one.mp hh.le _ hk _
    (mem_image.mpr ⟨.inr i.val,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩)

theorem only_light {j : B.Line J ι}
    (hl : (A.row j).role = .light) (hb : (A.row j).book = (H.sender i).book) :
    j = H.lightIndex i := by
  have hh := (H.flagged i).2.2.2.2
  obtain ⟨hp,he,_⟩ := (H.witness i).choose_spec
  apply A.at_pair j h.feasible (hb.trans he.symm)
  exact card_le_one.mp hh.le _ ((A.belongs _).mpr ⟨j,hb,hl,rfl⟩)
    _ ((A.belongs _).mpr ⟨_,he,hp,rfl⟩)

theorem only_rows {j : B.Line J ι}
    (hb : (A.row j).book = (H.sender i).book) (hl : (A.row j).role ≠ .late) :
    A.row j = H.sender i ∨ A.row j = H.light i := by
  cases hr : (A.row j).role with
  | both => exact (S.fixed j hr).elim
  | heads =>
    have hh := card_eq_zero.mp (H.flagged i).2.2.2.1
    have hm := A.member j
    rw [hb,hr,hh] at hm
    exact (notMem_empty _ hm).elim
  | light => exact .inr (congrArg A.row (H.only_light i hr hb))
  | prime =>
    obtain ⟨j',rfl⟩ := S.all_primes j (mem_filter.mpr ⟨mem_univ _,hr⟩)
    rw [S.prime] at hb ⊢
    exact .inl (congrArg (E.row h) ((H.flagged i).2.2.1 j' hb.symm).symm)
  | late => exact (hl hr).elim

include hs
theorem receiver (I' : C.Incidence (H.receipt i).dest.val T e k)
    (hd : e = H.Y.first (H.receipt i).dest → C.BasicKey e k →
      k ∈ ScarceTable.labels19 H.inbox (H.receipt i).dest)
    (hn : ¬K.secured b σ c T) : ¬Disjoint T (U b σ c) := by
  intro hg
  obtain ⟨_,he,hk,hm⟩ := (hs i K b σ c).2.2.2 _ _ _ I' hn hg
  exact hm (H.label i (hd he hk))

theorem tail (I' : C.Incidence (H.receipt i).dest.val T e k)
    (hn : ¬K.secured false σ c T) : ¬Disjoint T (U false σ c) :=
  fun hg => Bool.false_ne_true ((hs i K false σ c).2.2.2 _ _ _ I' hn hg).1

theorem book {j : B.Line J ι} (hb : (A.row j).book = (H.sender i).book)
    (hl : (A.row j).role ≠ .late)
    (hn : ¬K.secured true σ c (A.row j).contact) :
    ¬Disjoint (A.row j).contact (U true σ c) := by
  rcases H.only_rows i hb hl with he|he <;> rw [he] at hn ⊢
  · exact (hs i K true σ c).1 hn
  exact (hs i K true σ c).2.1 rfl hn

end RestrictedCohort
end WeakBatch

end
end Tuza.ColorPlan

