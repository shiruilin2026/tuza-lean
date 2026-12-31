import Tuza.Direct16Contacts

/-! ## §16. The price of each admissible split at a multiple row

Tests are upper bounds on actual purchases, so a permission shared at
a second red or prepayment by the opposite member can only improve them. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


open Credits.Priority
variable {o : Offer} {n : ℕ} {gates : Head16 V} {debit : Edges V → ℚ}

theorem tariff_nonregular16 (hn : ¬X.ToRegular i T) : tariff16 debit X i T = debit T := by
  simp [tariff16,designationFee,hn]

theorem paid16 (hn : ¬X.ToRegular i T) (hh : ∀ w s, ¬gates T w s)
    (hd : debit T ≤ 5 ∨ ¬A.paired16 T ∧ debit T ≤ A.limit16 T) : A.Offer16 gates debit T := by
  rcases hd with hd|⟨hp,hd⟩
  · exact .paid (by rwa [tariff_nonregular16 hn]) hh
  exact .transfer hp (by rwa [tariff_nonregular16 hn]) hh

theorem paid_high16 (hn : ¬X.ToRegular i T) (hh : ∀ w s, ¬gates T w s)
    (hd : debit T ≤ 12) (hl : A.limit16 T = 12) : A.Offer16 gates debit T :=
  A.paid16 hn hh (.inr ⟨A.not_paired16 (by rw [hl]; norm_num),by rwa [hl]⟩)

theorem paid_limit16 (hn : ¬X.ToRegular i T) (hh : ∀ w s, ¬gates T w s)
    (hd : debit T ≤ 9) (hp : ¬A.paired16 T) : A.Offer16 gates debit T :=
  A.paid16 hn hh (.inr ⟨hp,hd.trans (A.nine16 T)⟩)

theorem short16 (hn : ¬X.ToRegular i T) (hd : debit T = 0)
    (hh : ∀ w s, gates T w s → n ≤ (s T).val) (hc : 39 ≤ n) : A.Offer16 gates debit T :=
  .request (Offer16.free hn hd) hh (by omega) (fun _ => hc)

theorem slope16 (hn : ¬X.ToRegular i T) (hd : debit T = 0)
    (hh : ∀ w s, gates T w s → n ≤ (s T).val) (hc : 24 ≤ n)
    (hl : A.limit16 T = 12) : A.Offer16 gates debit T := by
  have hm : (24 : ℚ) ≤ n := by exact_mod_cast hc
  have hp : ¬A.paired16 T := A.not_paired16 (by rw [hl]; norm_num)
  by_cases he : n ≤ 72
  · exact .above_cut (Offer16.free hn hd) hh he (by rw [hl]; linarith only [hm])
      (fun h' => (hp h').elim)
  exact .request (Offer16.free hn hd) hh (by omega) (fun _ => by omega)

variable (J : C.PriorityJoin (X.entry i) S f g r)
include J h

omit J in
theorem pay_receive16 (hi : C.DistinctInputs) {j : Fin (singleCount F)}
    (B : X.MultipleRow j) (hne : i ≠ j) (ht : T ∈ A.ask16) (hu : T ∈ B.receive16)
    (hn : ¬X.ToRegular i T) (hh : ∀ w s, ¬gates T w s) (hd : debit T ≤ 39/4) :
    A.Offer16 gates debit T :=
  A.paid_high16 hn hh (hd.trans (by norm_num)) (A.relay16 h hi B hne ht hu)

theorem compare_offer16 (hn : ¬X.ToRegular i {f,g,r}) (hd : debit {f,g,r} = 0)
    (hh : ∀ w s, gates {f,g,r} w s → key w.1 g < key w.1 f) :
    A.Offer16 gates debit {f,g,r} := by
  apply Offer16.priority (p := g) (Offer16.free hn hd)
  · rw [A.join16 h J]
    exact fun he => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
      J.first (he ▸ J.second)
  rwa [A.join16 h J]

theorem reverse_offer16 (hn : ¬X.ToRegular i {f,g,r}) (hd : debit {f,g,r} = 0)
    (hh : ∀ w s, gates {f,g,r} w s → ¬key w.1 f < key w.1 g) :
    A.Offer16 gates debit {f,g,r} := by
  apply A.compare_offer16 h J hn hd
  intro w s hs
  exact lt_of_le_of_ne (not_lt.mp (hh w s hs)) fun he => disjoint_left.mp
    ((J.common h.feasible).separate h.feasible) J.first (key_injective w.1 he ▸ J.second)

include hi

theorem pay_guard16 (ht : {f,g,r} ∈ A.ask16) (H : C.Dispensable S {f,g,r})
    (hn : ¬X.ToRegular i {f,g,r}) (hh : ∀ w s, ¬gates {f,g,r} w s)
    (hd : debit {f,g,r} ≤ 39/4) : A.Offer16 gates debit {f,g,r} := by
  have hq := A.guard16 h hi J ht H
  have hl : 39/4 ≤ A.limit16 {f,g,r} := (by norm_num : (39:ℚ)/4 ≤ 43/4).trans hq
  exact A.paid16 hn hh (.inr ⟨A.not_paired16 hl,hd.trans hl⟩)

theorem duty16 (ht : {f,g,r} ∈ A.ask16) (D : C.DraftDuty S {f,g,r} o)
    (hc : o.price < 9) : A.limit16 {f,g,r} = 12 := by
  obtain ⟨e,he,hT,hq⟩ := D.duty.basic
  obtain ⟨_,_,_,_,_,hT'⟩ := C.mem_basicTriangles.mp hT
  have heT : e ∈ ({f,g,r} : Edges V) := by rw [hT']; simp
  have heq : e = g := by
    obtain ⟨j,rfl⟩ := (X.mem _).mp J.right
    exact X.join_right h J he heT
  subst e
  exact A.large16 h hi J ht ((hq.resolve_left (not_le.mpr hc)).imp And.right And.right)

/-- Priority at the standard and higher prices. The opposite individual
keeps the first 24 or 30 outcomes in the two discounted cases. -/
theorem duty_offer16 (ht : {f,g,r} ∈ A.ask16) (D : C.DraftDuty S {f,g,r} o)
    (hn : ¬X.ToRegular i {f,g,r}) (hd : debit {f,g,r} = 0)
    (hh : ∀ w s, gates {f,g,r} w s →
      if o.price < 9 then o.units ≤ (s {f,g,r}).val else key w.1 g < key w.1 f) :
    A.Offer16 gates debit {f,g,r} := by
  by_cases hc : o.price < 9
  · apply A.slope16 (n := o.units) hn hd _ (by cases o <;> decide) (A.duty16 h hi J ht D hc)
    simpa only [hc,↓reduceIte] using hh
  apply A.compare_offer16 h J hn hd
  simpa only [hc,↓reduceIte] using hh

/-- The same split with the opposite orientation of the random subset. -/
theorem duty_first16 (ht : {f,g,r} ∈ A.ask16) (D : C.DraftDuty S {f,g,r} o)
    (hn : ¬X.ToRegular i {f,g,r}) (hd : debit {f,g,r} = 0)
    (hh : ∀ w s, gates {f,g,r} w s →
      if o.price < 9 then (s {f,g,r}).val < 72 - o.units else key w.1 g < key w.1 f) :
    A.Offer16 gates debit {f,g,r} := by
  by_cases hc : o.price < 9
  · have hq := A.duty16 h hi J ht D hc
    apply Offer16.large (Offer16.free hn hd) _ (A.not_paired16 (by rw [hq]; norm_num)) hq.ge
    intro w s hs
    have hm := hh w s hs
    rw [ite_eq_left hc] at hm
    exact lt_of_lt_of_le hm (by cases o <;> decide)
  apply A.compare_offer16 h J hn hd
  simpa only [hc,↓reduceIte] using hh


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
