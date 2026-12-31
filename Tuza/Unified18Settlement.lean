import Tuza.Unified18Matching

/-! # Purchases with the actual residual tariffs on unpaired D′ sites -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace WeakBatch
variable {K : C.BlockKit} (B : WeakBatch K) (h : IsOptimal (triangles G) F)
    (E : C.PrimeBatch J) {ι : Type*} [Fintype ι] (N : ι → C.Nomination)

namespace Schema
variable {B h E N} {A : C.TicketSheet (B.Line J ι)} (S : B.Schema h E N A)

include S

theorem service :
    ∃ (Y : Order V → C.MarkBuy) (t : Order V → C.MarkTally),
      (∀ π, C.MarkBound (Y π) (t π) 21 (packingNumber G + 3 * E.pairs.card)) ∧
      (𝔼 π, C.tallyWeight (t π)) +
          ((∑ j ∈ E.singlesLeft, A.unpairedRate (B.loc ι j) : ℚ) : ℝ) ≤
        (((𝔼 π, markBill (C := C) (B.shared h A A.plain (blank C) π)) +
          (A.register h.feasible A.plain).individuals +
          (A.register h.feasible A.plain).allowance : ℚ) : ℝ) ∧
      (∀ π b σ c, B.shared h A A.plain (blank C) π b σ c ⊆ Y π b σ c) ∧
      (∀ π b σ c k, (N k).required b c → ¬Disjoint (N k).contact (Y π b σ c)) ∧
      (∀ π b σ c j, E.request j ∈ E.pairs →
        ¬K.secured b σ c (E.request j) → ¬Disjoint (E.request j) (Y π b σ c)) ∧
      ∀ π b σ c j, ¬K.secured b σ c (E.contact j) →
        ¬Disjoint (E.contact j) (Y π b σ c) := by
  obtain ⟨P,hp⟩ := S.matching
  obtain ⟨Y,t,hb,hw,hs,hq,hc⟩ := B.joint h A S.fixed P
  rw [S.remainder,sum_image B.loc_inj.injOn] at hw
  rw [hp] at hq
  refine ⟨Y,t,by simpa only [Fintype.card_coe] using hb,hw,hs,?_,?_,?_⟩
  · intro π b σ c k hk hd
    exact S.extra hk (hd.mono_right (hs π b σ c))
  · exact fun π b σ c j hj => hq π b σ c ⟨_,hj⟩
  intro π b σ c j
  have hj : B.loc ι j ∈ A.primes := mem_filter.mpr ⟨mem_univ _,by rw [S.prime,E.row_prime]⟩
  have hz := hc π b σ c _ hj
  rwa [S.prime,E.row_contact] at hz

end Schema
end WeakBatch

end
end Tuza.ColorPlan

