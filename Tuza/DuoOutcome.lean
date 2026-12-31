import Tuza.DuoDemand
import Tuza.ScarceOuter
import Tuza.LateLists

/-! # Outcomes of the local two-singleton payment rule
Requests for less than nine units carry their exceptional graph evidence.
The partner-side rules may discharge such requests individually. -/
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

def halfRequest (T : Edges V) (b : Bool) (U : Edges V) := b = true ∧ U = T

def bothRequests (T R : Edges V) (b : Bool) (U : Edges V) :=
  halfRequest T b U ∨ halfRequest R b U

def DuoDouble (C : ColorPlan G F) (S : Edges V) : Prop :=
  ∃ o x y u v, S = tri o x y ∧ C.DoubleOption o x y u v

def DuoLarge (C : ColorPlan G F) (S : Edges V) (f : Sym2 V) : Prop :=
  ∃ e g r s, C.ShortDuo S e f g r s ∧ 3 ≤ (C.exteriorBases e).card

structure DuoDuty (C : ColorPlan G F) (S T : Edges V) (o : Offer) : Prop where
  basic : ∃ e ∈ S, T ∈ C.basicTriangles e ∧
    (9 ≤ o.price ∨ (o = .large ∧ C.DuoLarge S e) ∨ (o = .doubled ∧ C.DuoDouble S))
  partner : SinglePartner F S T

def DuoPrime (C : ColorPlan G F) (S : Edges V) : Prop :=
  ∃ e f g r s, C.ShortDuo S e f g r s ∧ C.BaseKey g r ∧
    C.fullTriangles e = C.basicTriangles e ∧ (C.fullTriangles g).card ≤ 1 ∧
    ∃ T p, C.CommonContact S T e p r ∧
      ∃ b x a y, g = s(b, a) ∧ r = s(x, a) ∧ C.ShortMixed b x a y e p r ∧
        ∀ z side, Requests.Light C b x z side → z ≠ y

inductive BlockKit.DuoOutcome (K : C.BlockKit) (S : Edges V) : Prop where
  | stop (H : K.DuoPlan S (fun _ _ => False) 0)
  | one {T : Edges V} {o : Offer} (A : C.DuoDuty S T o) (H : K.DuoPlan S (halfRequest T) o.price)
  | two {T R : Edges V} {o : Offer} (A : C.DuoDuty S T o) (B : C.DuoDuty S R o)
      (H : K.DuoPlan S (bothRequests T R) (2 * o.price))
  | pattern (H : ∃ T R, C.PatternP S T R ∧ OpenTriad G F T ∧ OpenTriad G F R)
  | prime (H : C.DuoPrime S)

namespace RegularIndex
open Tuza.Requests
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)}

theorem duo_finish (H : K.DuoOutcome (X.entry i))
    (pay : ∀ T o, C.DuoDuty (X.entry i) T o → X.HeadBill K P D L i T (o.price : ℝ)) :
    X.MarkPageBill K P D L i 86 ∨ (∃ T R, C.PatternP (X.entry i) T R) ∨
      C.DuoPrime (X.entry i) := by
  cases H with
  | stop H =>
    refine .inl (X.finish_duo K P D L H ?_)
    simpa only [Rat.cast_zero] using X.empty_bill K P D L i
  | one A H => exact .inl (X.finish_duo K P D L H (pay _ _ A))
  | two A B H =>
    refine .inl (X.finish_duo K P D L H ?_)
    rw [Rat.cast_mul, Rat.cast_ofNat, two_mul]
    exact X.join_bill K P D L (pay _ _ A) (pay _ _ B)
  | pattern H =>
    obtain ⟨T,R,A,_⟩ := H
    exact .inr (.inl ⟨_,_,A⟩)
  | prime H => exact .inr (.inr H)

include h hi in
theorem duo_obstacle (H : K.DuoOutcome (X.entry i)) :
    X.MarkPageBill K P D L i 86 ∨ (∃ T R, C.PatternP (X.entry i) T R) ∨
      C.DuoPrime (X.entry i) ∨ ∃ T o, C.DuoDuty (X.entry i) T o ∧
        (C.WaitsForTail (X.entry i) T ∨ o.price < X.headRate D L i T) := by
  by_cases hf : ∃ T o, C.DuoDuty (X.entry i) T o ∧
      (C.WaitsForTail (X.entry i) T ∨ o.price < X.headRate D L i T)
  · exact .inr (.inr (.inr hf))
  suffices X.MarkPageBill K P D L i 86 ∨ (∃ T R, C.PatternP (X.entry i) T R) ∨
      C.DuoPrime (X.entry i) from this.imp_right (Or.imp_right Or.inl)
  apply X.duo_finish K P D L H
  intro T o A
  obtain ⟨e, he, ht, _⟩ := A.basic
  have hc : X.Cleared ∅ i T := by
    by_contra hn
    exact hf ⟨T, o, A, .inl (X.needs_opposite h hn)⟩
  have hh : X.headRate D L i T ≤ o.price := le_of_not_gt fun hn => hf ⟨T, o, A, .inr hn⟩
  exact X.head_estimate h hi K P D L ht he A.partner hc (by exact_mod_cast hh)

end RegularIndex
end
end Tuza.ColorPlan
