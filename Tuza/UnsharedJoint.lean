import Tuza.UnsharedEstimate

/-! # Bounds with one matched exception, without exceptions, or with a spare slot -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
open Credits (bit halfPow)
open Credits.Priority (key wins_pair)
variable (L : C.KLabels X.shortMembers) (M : ShortGrouping X.shortMembers L.red L.spoke)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}
    {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}

private theorem four_units {e n d : ℕ} (he : e ≤ 1) (hc : 2*e+n+d ≤ 4) :
    uPrice n d e 0 + 4*(4 - (2*(e:ℚ)+n+d)) ≤ 177/2 ∧
      (2*e+n+d ≤ 3 → uPrice n d e 0 + 4*(4 - (2*(e:ℚ)+n+d)) ≤ 88) := by
  have hh : ∀ e : Fin 2, ∀ n d : Fin 5, 2*e.val+n.val+d.val ≤ 4 →
      uPrice n.val d.val e.val 0 + 4*(4 - (2*(e.val:ℚ)+n.val+d.val)) ≤ 177/2 ∧
      (2*e.val+n.val+d.val ≤ 3 →
        uPrice n.val d.val e.val 0 + 4*(4 - (2*(e.val:ℚ)+n.val+d.val)) ≤ 88) := by
    decide +kernel
  exact hh ⟨e,by omega⟩ ⟨n,by omega⟩ ⟨d,by omega⟩ hc

theorem u_price_bounds {e n d k : ℕ} (he : e ≤ 1) :
    (2*e+n+d ≤ 4 → 2*e+n+d+k ≤ 5 → uPrice n d e k ≤ 185/2) ∧
    (2*e+n+d ≤ 3 → 2*e+n+d+k ≤ 4 → uPrice n d e k ≤ 88) ∧
    (2*e+n+d+k ≤ 3 → uPrice n d e k ≤ 84) := by
  have hk : uPrice n d e k = uPrice n d e 0 + 4*k := by unfold uPrice; push_cast; ring
  rw [hk]
  constructor
  · intro hx hy
    have hy' : 2*(e:ℚ)+n+d+k ≤ 5 := by exact_mod_cast hy
    linarith only [hy',(four_units he hx).1]
  constructor
  · intro hx hy
    have hy' : 2*(e:ℚ)+n+d+k ≤ 4 := by exact_mod_cast hy
    linarith only [hy',(four_units (n := n) (d := d) he (by omega)).2 hx]
  intro hy
  have hy' : 2*(e:ℚ)+n+d+k ≤ 3 := by exact_mod_cast hy
  linarith only [hy',(four_units (n := n) (d := d) he (by omega)).2 (by omega)]

variable (hi' : i ∈ X.outsiders X.paidSitesAll) (H : X.GiantLong i f)
    (A : C.Giant (X.entry i) f g m a r j') (J : C.SideBase (X.entry i) f p b d t)
    (ho : t ∉ extended G F) (K : C.BlockKit) (P : X.Plans)
include h hi hi' H

theorem u_sparse (hn : 2 * (C.exteriorBases f).card + (X.splitsLong X.paidSitesAll i f).card +
      (X.uBills L M i f).card + (X.enabledOrders P i f).card ≤ 3) :
    X.MarkClaim K P X.paidSitesAll (X.uSelected L M) i 84 := by
  have he : (C.exteriorBases f).card ≤ 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,E,_⟩ := H
    exact E.long_options h
  exact X.u_estimate h hi L M hi' H K P (by exact_mod_cast (u_price_bounds he).2.2 hn)

include A J ho

omit hi' H in
theorem u_total_count :
    let n := (X.splitsLong X.paidSitesAll i f).card
    let u := (X.uBills L M i f).card
    let x := (X.uList L M i f \ C.slotContacts (X.entry i) f r d t).card
    let e := (C.exteriorBases f).card
    let k := (X.enabledOrders P i f).card
    2*e+n+u ≤ 3+x ∧ 2*e+n+u+k ≤ 4+x := by
  have he := A.long_options h
  obtain ⟨hn,hk,hx⟩ := X.u_count h hi L M A J ho P
  by_cases hb : (C.exteriorBases f).Nonempty
  · obtain ⟨_,_⟩ := hx hb
    exact ⟨by omega,by omega⟩
  have hh := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb)
  exact ⟨by omega,by omega⟩

theorem u_only_slots (hs : X.uList L M i f ⊆ C.slotContacts (X.entry i) f r d t) :
    X.MarkClaim K P X.paidSitesAll (X.uSelected L M) i 88 := by
  obtain ⟨hn,hk⟩ := X.u_total_count h hi L M A J ho P
  have hx := card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr hs)
  rw [hx,add_zero] at hn hk
  exact X.u_estimate h hi L M hi' H K P (by exact_mod_cast (u_price_bounds (A.long_options h)).2.1 hn hk)

theorem u_plus_matched (hs : X.splitsLong X.paidSitesAll i f ⊆ C.slotContacts (X.entry i) f r d t) :
    X.MarkClaim K P X.paidSitesAll (X.uSelected L M) i (185/2) := by
  obtain ⟨hn,hk⟩ := X.u_total_count h hi L M A J ho P
  have hle : X.uList L M i f \ C.slotContacts (X.entry i) f r d t ⊆
      X.uBills L M i f \ C.slotContacts (X.entry i) f r d t := by
    intro T ht
    obtain ⟨ht,hh⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨(mem_union.mp ht).resolve_left (fun h => hh (hs h)),hh⟩
  have hx := (card_le_card hle).trans (X.u_original_one h hi L M hi' A J ho H)
  have hh := (u_price_bounds (d := (X.uBills L M i f).card)
    (n := (X.splitsLong X.paidSitesAll i f).card) (k := (X.enabledOrders P i f).card) (A.long_options h)).1
    (by omega) (by omega)
  have hq := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hq
  exact X.u_estimate h hi L M hi' H K P hq

end
end Tuza.ColorPlan.RegularIndex
