import Tuza.MultipleLinkedRemainder
import Tuza.Contracts

/-! # Converting paid and sponsored heads obligations into contract claims (§16) -/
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
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

variable (M : Contract C) {p q : ℝ} {y : ℚ}

def SponsoredHead (T : Edges V) : Prop := ∀ w s c, X.Sponsored D M w s true c T

def FixedClaim (R : C.TicketSite (X.entry i)) (fee : ℚ) (q : ℝ) : Prop :=
  ∃ (Q : JointDraw V → X.Orders) (A : JointDraw V → Draw (ContactIndex V) → C.MarkBuy),
    (𝔼 w, X.ClaimCost P Q A w) + fee ≤ q ∧
      (∀ w, X.ContractDraw K D L M i w R (Q w) (A w)) ∧
      (∀ j, (R.request j).role ≠ .both ∧ (R.request j).paired = false)

theorem fixed_charge (fee : ℚ) (R : C.TicketSite (X.entry i)) (hr : R.DuoRoles)
    (A : C.MarkBuy) (H : X.PartialBill K P D L i U p)
    (hm : ∀ w s b c T, M i w s b c T → ∀ σ, ¬K.secured b σ c T → ¬Disjoint T (A b σ c))
    (hc : ∀ b σ c T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A b σ c) →
        R.Due T b c ∨ U b T ∨ b = true ∧ X.SponsoredHead D M T)
    (hp : (markBill (C := C) A : ℝ) + fee + p ≤ q) :
    X.FixedClaim K P D L M R fee q := by
  obtain ⟨Q,B,hB,cB⟩ := H
  refine ⟨fun _ => Q,fun w s b σ c => A b σ c ∪ B w b s c,?_,?_,hr.safe⟩
  · have hb (w) :
        (𝔼 s,markBill (C := C) (fun b σ c => A b σ c ∪ B w b s c)) ≤
        markBill (C := C) A + Tuza.Requests.bill (B w) := by
      have h' := expect_le_expect (s := univ) fun s _ =>
        MarkBuy.union_bound (C := C) A (fun b _ c => B w b s c)
      rw [expect_add_distrib,Fintype.expect_const,mark_split (C := C)] at h'
      exact h'
    have hh := expect_le_expect (s := univ) fun w _ => hb w
    rw [expect_add_distrib,Fintype.expect_const] at hh
    have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
    rw [Rat.cast_add] at hh'
    unfold ClaimCost
    rw [expect_add_distrib,Fintype.expect_const]
    have hc' := show X.totalOrders P Q +
        (↑(𝔼 w, 𝔼 s, markBill (C := C) (fun b σ c => A b σ c ∪ B w b s c)) : ℝ) +
        (↑fee : ℝ) ≤ q by linarith only [hh',hB,hp]
    simpa [Fintype.expect_eq_sum_div_card] using hc'
  intro w
  constructor
  · intro b σ c s T hT hu ha
    exact hm w s b c T hT σ hu (ha.mono_right subset_union_left)
  intro b σ c s T e k I hd hu ha
  rcases hc b σ c T e k I hd hu (ha.mono_right subset_union_left) with hR|hU|⟨rfl,hS⟩
  · exact .inr (.inr (.inl hR))
  · exact .inr (.inr (.inr (cB w b σ c s T e k I hd hu (ha.mono_right subset_union_right) hU)))
  exact .inl (hS w s c)

theorem fixed_home (fee : ℚ) (he : X.entry i = S)
    (R : C.TicketSite (X.entry i)) (hr : R.DuoRoles)
    (A : (V → Bool) → Edges V) (B : K.HomeCost S y) (H : X.PartialBill K P D L i U p)
    (hm : ∀ w s b c T, M i w s b c T → ∀ σ, ¬ K.secured b σ c T →
      b = true ∧ ¬Disjoint T (A c))
    (hc : ∀ σ c T e k, C.Incidence S T e k →
        ¬C.Dispensable S T → ¬K.secured true σ c T → Disjoint T (A c) →
        R.Due T true c ∨ U true T ∨ X.SponsoredHead D M T)
    (hp : ((72 * (𝔼 c, ((A c).card : ℚ)) + y + fee : ℚ) : ℝ) + p ≤ q) :
    X.FixedClaim K P D L M R fee q := by
  obtain ⟨Y,hY,hq⟩ := B
  refine X.fixed_charge K P D L M fee R hr (fun b σ c => if b then A c else Y c σ) H ?_ ?_ ?_
  · intro w s b c T hT σ hu
    obtain ⟨rfl,ht⟩ := hm w s b c T hT σ hu
    exact ht
  · intro b σ c T e k I hd hu ha
    rw [he] at I hd
    cases b
    · exact (hY c σ T e k I hd hu ha).elim
    exact (hc σ c T e k I hd hu ha).imp_right (Or.imp_right fun h => ⟨rfl,h⟩)
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
  have hv := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hv hp ⊢
  linarith only [hp,hv]

theorem contract_charge (R : C.TicketSite (X.entry i)) (hr : R.DuoRoles)
    (A : C.MarkBuy) (H : X.PartialBill K P D L i U p)
    (hm : ∀ w s b c T, M i w s b c T → ∀ σ, ¬K.secured b σ c T → ¬Disjoint T (A b σ c))
    (hc : ∀ b σ c T e k, C.Incidence (X.entry i) T e k →
        ¬C.Dispensable (X.entry i) T → ¬K.secured b σ c T → Disjoint T (A b σ c) →
        R.Due T b c ∨ U b T ∨ b = true ∧ X.SponsoredHead D M T)
    (hp : (markBill (C := C) A : ℝ) + R.fee + p ≤ q) :
    X.ContractClaim K P D L M i q :=
  ⟨R,X.fixed_charge K P D L M R.fee R hr A H hm hc hp⟩

theorem contract_home (he : X.entry i = S)
    (R : C.TicketSite (X.entry i)) (hr : R.DuoRoles)
    (A : (V → Bool) → Edges V) (B : K.HomeCost S y) (H : X.PartialBill K P D L i U p)
    (hm : ∀ w s b c T, M i w s b c T → ∀ σ, ¬ K.secured b σ c T →
      b = true ∧ ¬Disjoint T (A c))
    (hc : ∀ σ c T e k, C.Incidence S T e k →
        ¬C.Dispensable S T → ¬K.secured true σ c T → Disjoint T (A c) →
        R.Due T true c ∨ U true T ∨ X.SponsoredHead D M T)
    (hp : ((72 * (𝔼 c, ((A c).card : ℚ)) + y + R.fee : ℚ) : ℝ) + p ≤ q) :
    X.ContractClaim K P D L M i q :=
  ⟨R,X.fixed_home K P D L M R.fee he R hr A B H hm hc hp⟩

end RegularIndex
end
end Tuza.ColorPlan
