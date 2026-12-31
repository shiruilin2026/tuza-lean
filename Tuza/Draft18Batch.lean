import Tuza.Draft18Protect
import Tuza.Joint18Partition

/-! # Section 18. Forming the register from local nominations

The prime batch consists of D′ users with exterior base contacts.
Duplicated requests inside that batch are paired automatically. A user
with a partner outside it is left for Section 19. For the general
assembly with marked or absent partners see Assembly.simultaneous18.
The other uses are supplied by TicketSite at the other singles.
No register, orientation, extra bits or pairing are assumed.
-/
namespace Tuza.ColorPlan.TicketSite
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {E : Finset (Finset (Sym2 V))}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (B : C.PrimeBatch J) (P : ∀ i : E, C.TicketSite i.val)
    (hn : ∀ i j, ((P i).request j).role ≠ .prime)
    (ho : ∀ i, B.single i ∉ E)
    {X : C.MarkBuy} {x : C.MarkTally} {d : ℕ} {n : ℝ}

/-- The pre-cut data are entirely independent of which purchases
the other rules will make for a particular draw. -/
structure Setup18 (h : IsOptimal (triangles G) F) (B : C.PrimeBatch J)
    (P : ∀ i : E, C.TicketSite i.val) where
  A : C.TicketSheet (J ⊕ Slots P)
  S : A.Assembly B.pairs
  prime : ∀ i, A.row (.inl i) = B.row h i
  other : ∀ i j, A.row (.inr ⟨i,j⟩) = (P i).request j
  separate : A.Separate
  outside : S.outside = 0
  terms : S.terms ≤ 3 * B.pairs.card
  requests : ∀ T, (S.claim T).request = T.val
  remaining : A.unpairedRows = B.singlesLeft.image Sum.inl

include hn ho in
theorem register18 : Nonempty (Setup18 h B P) := by
  obtain ⟨A,ha,hs⟩ := sheet P h.feasible
  have hf (j : Slots P) : (A.row j).role ≠ .prime := by
    rw [ha]
    exact hn j.1 j.2
  have hd : ∀ i j, B.contact i ≠ (A.row j).contact := by
    apply B.apart h A
    intro i j he
    rw [ha] at he
    have heq := singleton_injective (h.feasible.owner (B.rule i).single (P j.1).single
      (show (row P j).demand ∈ support {B.single i} by simpa using he)
      (by simpa [row] using (P j.1).demand j.2))
    exact ho i (heq.symm ▸ j.1.property)
  obtain ⟨S,hS,hQ,ht⟩ := B.assembled h A hf hd
  refine ⟨⟨_,S,fun _ => rfl,fun i j => by
    change A.row ⟨i,j⟩ = _
    rw [ha]; rfl,
    B.merge_separate h A hd hs,hS,ht,hQ,?_⟩⟩
  ext j
  rw [B.merge_left h A hf hd]
  simp only [mem_image]

namespace Setup18
variable {h B P} (R : Setup18 h B P)

theorem rates :
    (∑ j, (R.A.row j).role.rate) = 28 * Fintype.card J + ∑ i, ∑ j, ((P i).request j).role.rate := by
  rw [Fintype.sum_sum_type]
  have he : (∑ j : Slots P, (R.A.row (.inr j)).role.rate) = ∑ i, ∑ j, ((P i).request j).role.rate := by
    rw [← charge P]
    exact sum_congr rfl fun j _ => by rw [R.other j.1 j.2]; rfl
  rw [he]
  simp [R.prime,B.row_prime,TicketRole.rate,mul_comm]

def price (i : J) : ℚ := R.A.tariff18 (.inl i)

theorem price_eq (i : J) :
    R.price i = if R.A.restricted18 (B.row h i).book then 43/4 else 12 := by
  simp only [price,TicketSheet.tariff18,R.prime]

theorem pay (hx : ∀ i j, ((P i).request j).role = .both → ((P i).request j).local18 X)
    (hl : C.MarkBound X x d n) :
    ∃ Y t, R.S.Settled18 h (R.A.guard18 h hi) X x d n Y t := by
  apply R.S.simultaneous18 h hi R.separate _ hl
  rintro (i|⟨i,j⟩)
  · rw [R.prime,B.row_prime]
    intro he
    contradiction
  rw [R.other]
  exact hx i j

variable {Y : C.MarkBuy} {t : C.MarkTally} (H : R.S.Settled18 h (R.A.guard18 h hi) X x d n Y t)
include H

theorem cost :
    C.tallyWeight t + ((∑ i ∈ B.singlesLeft, R.price i : ℚ) : ℝ) ≤
      C.tallyWeight x + 14 * C.release.card + 28 * Fintype.card J +
        ((∑ i, ∑ j, ((P i).request j).role.rate : ℚ) : ℝ) := by
  have hw := H.cost
  rw [R.remaining,sum_image Sum.inl_injective.injOn,R.rates,
    R.outside,Nat.cast_zero,mul_zero,add_zero,Rat.cast_add,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_ofNat,← add_assoc] at hw
  exact hw

theorem locality :
    C.MarkBound Y t (max d 21) (n + C.release.card + 3 * B.pairs.card) := by
  apply H.localCount.relax le_rfl
  exact add_le_add le_rfl (by exact_mod_cast R.terms)

theorem paired (K : C.BlockKit) b σ c i (hp : B.request i ∈ B.pairs)
    (hm : ¬K.secured b σ c (B.request i)) : ¬Disjoint (B.request i) (Y b σ c) := by
  have hh := H.request K b σ c ⟨_,hp⟩
  rw [R.requests] at hh
  exact hh hm

theorem prime_contact (K : C.BlockKit) b σ c i (hm : ¬K.secured b σ c (B.contact i)) :
    ¬Disjoint (B.contact i) (Y b σ c) := by
  have hh := H.contact b σ c (.inl i)
  rw [R.prime,B.row_contact] at hh
  apply hh
  rw [← B.row_contact h i] at hm
  exact ⟨(B.row h i).activated h.feasible hm,by simp [B.row_prime]⟩

theorem other_contact b σ c i j (hm : ((P i).request j).required b c) :
    ¬Disjoint ((P i).request j).contact (Y b σ c) := by
  have hh := H.contact b σ c (.inr ⟨i,j⟩)
  rw [R.other] at hh
  exact hh hm

end Setup18
end
end Tuza.ColorPlan.TicketSite
