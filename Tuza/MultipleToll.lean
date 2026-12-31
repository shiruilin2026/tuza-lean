import Tuza.MultipleUnpaid

/-! # Paying for remote sponsorship at the low sites (§16) -/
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


open MultipleLengths

def toll (E : Finset (Edges V)) (T : Edges V) : ℚ := if T ∈ E then 39/4 else 0

def tollSum (E : Finset (Edges V)) (f : Sym2 V) (C : ColorPlan G F) : ℚ :=
  ∑ T ∈ C.basicTriangles f, toll E T

theorem toll_count (E : Finset (Edges V)) (f : Sym2 V) (C : ColorPlan G F) :
    tollSum E f C = (39/4) * (E ∩ C.basicTriangles f).card := by
  have hs : (C.basicTriangles f).filter (· ∈ E) = E ∩ C.basicTriangles f := by
    ext T
    simp [and_comm]
  rw [tollSum]
  simp only [toll,←sum_filter,hs,sum_const,nsmul_eq_mul]
  ring

theorem toll_absent (hn : ∀ T ∈ C.basicTriangles f, T ∉ E) : tollSum E f C = 0 :=
  sum_eq_zero fun T ht => ite_eq_right (hn T ht)

variable (M : Contract C)
    (hp : ∀ T ∈ E, X.SponsoredHead D M T)

include hp in
theorem one_with_toll (ht : X.EndPaid D M i T) :
    X.oneDue D L M i T + toll E T ≤ 39/4 := by
  unfold toll
  by_cases he : T ∈ E
  · rw [ite_eq_left he,oneDue,ite_eq_left (hp _ he)]
    norm_num
  rw [ite_eq_right he]
  linarith only [X.protected_single D L M ht]

include hp in
theorem pair_with_toll (ht : X.EndPaid D M i T) (hr : X.EndPaid D M i R)
    (hn : T ≠ R) (hl : C.basicTriangles f = {T,R}) :
    X.pairDue D L M i T R + tollSum E f C ≤ 39/2 := by
  rw [tollSum,hl,sum_insert (by simpa using hn : T ∉ ({R} : Finset _)),sum_singleton]
  by_cases hh : X.SponsoredHead D M T ∨ X.SponsoredHead D M R
  · rw [pairDue,ite_eq_left hh]
    linarith only [X.one_with_toll D L M hp ht,X.one_with_toll D L M hp hr]
  have ht' : T ∉ E := fun h => hh (.inl (hp T h))
  have hr' : R ∉ E := fun h => hh (.inr (hp R h))
  simp only [toll,ht',hr',↓reduceIte]
  linarith only [X.protected_pair D L M ht hr hn]

end RegularIndex
end
end Tuza.ColorPlan
