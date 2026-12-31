import Tuza.ShortDuty

/-! # Net prices at an individual remaining K member (§15)

The same book page determines both permission to omit and the set
of regular requests. The two charges therefore use one draw. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace RegularIndex
variable (X : C.RegularIndex) (P : X.Plans)
    (S : Finset (Sym2 V)) (f r : Sym2 V) (hf : IsFeasible (triangles G) F)

def shortOrders (selected : Prop) : X.Orders :=
  X.headOrders S f (if selected then X.nonObligationNeighbors S f r else ∅) hf

include h hinj
theorem shortOrders_total (selected : Prop) :
    X.totalOrders P (X.shortOrders S f r hf selected) =
      (bit selected : ℝ) * (4 * ∑ z ∈ X.nonObligationNeighbors S f r, P.p z) := by
  rw [shortOrders,X.headOrders_total h hinj]
  · by_cases hh : selected <;> simp [hh,bit]
  intro z hz
  split at hz
  · obtain ⟨b,t,W,_⟩ := (mem_filter.mp hz).2
    exact ⟨b,t,W⟩
  simp at hz

theorem shortOrders_hit (K : C.BlockKit) {z : X.sites}
    (W : C.CommonContact S (X.single z) f e t) (ht : t ∉ extended G F)
    (hu : {f,e,t} ∉ C.longObligations f r) {selected : Prop} (hs : selected)
    (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V)) (c : V → Bool) (σ : C.B → Fin 3) :
    ¬Disjoint {f,e,t} (X.protectedEdges K (X.shortOrders S f r hf selected) w true π c σ) := by
  refine X.headOrders_hit h hinj S f _ hf K ?_ W w π c σ
  rw [ite_eq_left hs]
  exact mem_filter.mpr ⟨mem_univ _,e,t,W,ht,hu⟩

end RegularIndex

def shortBill (C : ColorPlan G F) (X : C.RegularIndex) (P : X.Plans)
    (S : Finset (Sym2 V)) (f e a r : Sym2 V) (hf : IsFeasible (triangles G) F) (selected : Prop) :=
  (72 * (𝔼 c, ((C.shortLong f e a r true selected c).card : ℚ)) +
   44 * (𝔼 c, ((C.shortLong f e a r false selected c).card : ℚ)) : ℚ) +
    X.totalOrders P (X.shortOrders S f r hf selected)

namespace ShortSpoke
variable (A : C.ShortSpoke S f e a r i) (X : C.RegularIndex) (P : X.Plans)
include A h hinj

theorem bill_bound (selected : Prop) :
    C.shortBill X P S f e a r h.feasible selected ≤
      87 + (bit selected : ℝ) * (72 * (mass (C.urgent f e a r) : ℝ) +
        4 * (∑ z ∈ X.nonObligationNeighbors S f r, P.p z) - 36) := by
  rw [shortBill,X.shortOrders_total h hinj]
  have hh := (Rat.cast_le (K := ℝ)).mpr (A.shortLong_mean h true selected)
  have ht := (Rat.cast_le (K := ℝ)).mpr (A.shortLong_mean h false selected)
  by_cases hs : selected <;> norm_num [bit,hs] at hh ht ⊢ <;> linarith only [hh,ht]

/-- A prepaid member keeps its long edge, for a transfer of one.
The additional marked payment is bounded separately. -/
theorem prepaid :
    C.shortBill X P S f e a r h.feasible False ≤ 86+1 := by
  simpa [bit,show (86:ℝ)+1=87 by norm_num] using A.bill_bound h hinj X P False

theorem bill_mean :
    (𝔼 σ, C.shortBill X P S f e a r h.feasible (shortPage i a σ)) ≤
      69 + 36 * (mass (C.urgent f e a r) : ℝ) +
        2 * (∑ z ∈ X.nonObligationNeighbors S f r, P.p z) := by
  have hh : (𝔼 σ, (bit (shortPage i a σ) : ℝ)) = 1/2 := by
    have hu := congrArg Rat.cast (A.selected_half) (α := ℚ) (β := ℝ)
    simpa [mass,Fintype.expect_eq_sum_div_card] using hu
  have he := expect_le_expect (s := univ) fun σ _ => A.bill_bound h hinj X P (shortPage i a σ)
  rw [expect_add_distrib,Fintype.expect_const,← expect_mul,hh] at he
  linarith only [he]

/-- Unmarked K pays at most 86. With any addition off f the spare
room is at least 11/3. -/
theorem bill (marked : Bool) (hm : marked = true → ∃ m, C.Giant S f e m a r i) :
    (𝔼 σ, C.shortBill X P S f e a r h.feasible (shortPage i a σ)) +
      (if marked then 11/3 else 0) ≤ 86 := by
  have hb := A.bill_mean h hinj X P
  by_cases ho : (C.longObligations f r).Nonempty
  case neg =>
    rw [urgent_empty ho] at hb
    cases marked <;> norm_num at hb ⊢ <;> linarith only [hb,A.six_cap h X P]
  have hh := A.four_cap h X P ho
  obtain ⟨T,ht⟩ := ho
  rcases A.long_form h ht with ⟨b,rfl,ht'⟩|⟨b,t,rfl,ht',ha,hout,hn⟩
  · have hu := (Rat.cast_le (K := ℝ)).mpr (A.urgent_bound h ht ht' A.outer)
    cases marked <;> norm_num at hu ⊢ <;> linarith only [hb,hh,hu]
  have hfalse : marked ≠ true := fun hd => by
    obtain ⟨_,H⟩ := hm hd
    exact H.no_spoke h ha hout ht'
  have hu := (Rat.cast_le (K := ℝ)).mpr (A.urgent_bound h ht ht' hout)
  norm_num [hn,hfalse] at hu ⊢
  linarith only [hb,hh,hu]

end ShortSpoke
end
end Tuza.ColorPlan
