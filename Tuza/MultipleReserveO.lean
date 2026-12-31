import Tuza.DispPrice

/-! # Omitting a dispensable head pays the full O pattern, including every tail -/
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


theorem reserve_O (A : C.PatternO (X.entry i) T) (hd : C.Dispensable (X.entry i) S) :
    X.MarkClaim K P D L i 78 := by
  obtain ⟨r,t,U,W,Z,⟨Y,Y',H⟩,⟨Z₁,Z₂,J⟩,hh⟩ := A.rules
  let N : Edges V → Gate (ContactIndex V) :=
    fun T => if T = S then lightGate else noneAllowed _
  let B := cancelPair (N T) (N U) Y Y' r
  let R := cancelPair (N W) (N Z) Z₁ Z₂ t
  have hq : Tuza.Requests.bill (fun b s c => B b s c ∪ R b s c) ≤ 78 := by
    have hp : 72 ≤ units (N T) + units (N U) + units (N W) + units (N Z) := by
      obtain ⟨_,P',κ,hP,j,hj⟩ := hd
      have hS := hh (hP.2 j)
      rw [hj] at hS
      have hn : units (N S) = 72 := by rw [show N S = lightGate from ite_eq_left rfl,units_light]
      rcases hS with he|he|he|he <;> rw [he] at hn <;>
        linarith only [hn,units_nonneg (N T),units_nonneg (N U),units_nonneg (N W),units_nonneg (N Z)]
    apply (bill_union B R).trans
    unfold B R
    linarith only [hp,H.rates.relief (N T) (N U) r,J.rates.relief (N W) (N Z) t]
  refine ⟨TicketSite.nil C (X.entry_single i),fun _ => X.noRequests,
    fun _ s b _ c => B b s c ∪ R b s c,?_,?_,fun j => False.elim (notMem_empty _ j.property)⟩
  · rw [Fintype.expect_const,mark_splits,TicketSite.nil_fee,X.no_orders]
    simpa using (Rat.cast_le (K := ℝ)).mpr hq
  intro w b σ c s G' e k I hn hu ha
  obtain ⟨hl,hr⟩ := disjoint_union_right.mp ha
  have h₁ := H.protects (N T) (N U) K b σ c s
  have h₂ := J.protects (N W) (N Z) K b σ c s
  exfalso
  have hp : N G' b s := by
    rcases hh I with rfl|rfl|rfl|rfl
    · exact h₁.1 hu hl
    · exact h₁.2 hu hl
    · exact h₂.1 hu hr
    exact h₂.2 hu hr
  have hne : G' ≠ S := fun he => hn (he.symm ▸ hd)
  rw [show N G' = noneAllowed _ from ite_eq_right hne] at hp
  exact hp

end RegularIndex
end
end Tuza.ColorPlan
