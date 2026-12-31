import Tuza.DuoTickets
import Tuza.HeadsBill

/-! # Local expenses and optional request bills at a pair of short demands -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

namespace BlockKit
variable {O : Bool → Edges V → Prop} {p q z n : ℚ}

def DuoPlan (K : C.BlockKit) (S : Edges V) (O : Bool → Edges V → Prop) (p : ℚ) : Prop :=
  ∃ (R : C.TicketSite S) (A : C.MarkBuy), R.DuoRoles ∧ (∀ σ, Cut.Reads 21 (A true σ)) ∧
    markBill (C := C) A + R.fee + p ≤ 86 ∧
    ∀ b σ c T e k, C.Incidence S T e k → ¬C.Dispensable S T → ¬K.secured b σ c T →
      Disjoint T (A b σ c) → R.Due T b c ∨ O b T

theorem DuoPlan.make (H : K.HomeCost S q) (R : C.TicketSite S) (hr : R.DuoRoles)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hc : ∀ σ c T e k, C.Incidence S T e k → ¬C.Dispensable S T → ¬K.secured true σ c T →
      Disjoint T (Z c) → R.Due T true c ∨ O true T)
    (hp : 72 * (𝔼 c, ((Z c).card : ℚ)) + q + R.fee + p ≤ 86) :
    K.DuoPlan S O p := by
  obtain ⟨A, hA, hq⟩ := H
  refine ⟨R, fun b σ c => if b then Z c else A c σ, hr, fun _ => hl, ?_, ?_⟩
  · simp only [markBill, ↓reduceIte, Bool.false_eq_true, Fintype.expect_const]
    linarith only [hp, hq]
  rintro (_|_) σ c T e k I hd hn hh
  · exact False.elim (hA c σ T e k I hd hn hh)
  exact hc σ c T e k I hd hn hh

theorem DuoPlan.lights (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F)
    (H : K.HomeCost S q) (L : C.Lights S U n)
    (Z : (V → Bool) → Edges V) (hl : Cut.Reads 21 Z)
    (hz : 72 * (𝔼 c, ((Z c).card : ℚ)) ≤ z)
    (hc : ∀ σ c T e k, C.Incidence S T e k → ¬C.Dispensable S T → ¬K.secured true σ c T →
      Disjoint T (Z c) → T ∈ U ∨ O true T)
    (hp : z + q + n * (27/4) + p ≤ 86) : K.DuoPlan S O p := by
  obtain ⟨R, _, hr, hq, hd⟩ := TicketSite.light_receipt hf hs L.1
  exact DuoPlan.make H R hr Z hl (fun σ c T e k I hD hn hh =>
    (hc σ c T e k I hD hn hh).imp_left (fun ht => hd K σ c T ht hn))
    (by linarith only [hq, hp, hz, L.2])

theorem DuoPlan.scaled {E : Selects V} {d : ℕ}
    (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (H : K.LocalScaled S E q d)
    (hl : d ≤ 21) (L : C.Lights S U n)
    (hu : ∀ T e k, C.Incidence S T e k → E e k T → T ∈ U) (hp : q + n * (27/4) ≤ 86) :
    K.DuoPlan S (fun _ _ => False) 0 := by
  obtain ⟨A, hw, hh, hA⟩ := H
  obtain ⟨R, _, hr, hq, hd⟩ := TicketSite.light_receipt hf hs L.1
  refine ⟨R, fun b σ c => A b c σ, hr, fun σ => (hw σ).mono hl, ?_, ?_⟩
  · unfold markBill
    linarith only [hA, hq, hp, L.2]
  intro b σ c T e k I _ hn hD
  obtain ⟨rfl, he⟩ := (hh b c σ T e k I hn).resolve_left (fun h => h hD)
  exact .inl (hd K σ c T (hu T e k I he) hn)

end BlockKit

namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)}

theorem finish_duo {O : Bool → Edges V → Prop} {p : ℚ}
    (H : K.DuoPlan (X.entry i) O p)
    (B : X.PartialBill K P D L i O (p : ℝ)) : X.MarkPageBill K P D L i 86 := by
  obtain ⟨R, A, hr, _, hp, hc⟩ := H
  exact X.finish_bill K P D L R hr.safe A B hc (by exact_mod_cast hp)

end RegularIndex

end
end Tuza.ColorPlan
