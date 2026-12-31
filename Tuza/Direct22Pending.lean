import Tuza.Direct22Registry

/-! ## §22. Obligations still visible at a contact -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

namespace Registry
variable {R : Registry L} {μ : L.other → Moves V} {Q : Edges V → X.Orders}
    {M : L.other → X.Orders} {a₀ : L.other}

variable (R : Registry L) (μ : L.other → Moves V) (N : Edges V → Tuza.Requests.Neighbor)
    (h : IsOptimal (triangles G) F) (P : X.Plans) (W₀ : Wire X)
    (v₀ : JointDraw V → Supply F) (long : Fin (singleCount F) → Edges V → Prop)
    (Q : Edges V → X.Orders)

def pending (w : JointDraw V) (s : Coin V) (b : Bool) (i : Fin (singleCount F))
    (T : Edges V) :=
  (i ∈ R.paired ∧ b = false) ∨
  (∃ a, L.siteNo a = i ∧ ((R.row a).port T).active ∧ b = true ∧ ¬ (μ a T).gate w s) ∨
  (∃ m, L.Sends (X.entry i) T m ∧ ¬(m.rule (N T)).policy.granted b (s T))

structure Guards (T : Edges V) : Prop where
  both : ∀ (z : Ends X T), z.i ∈ late X → z.j ∈ late X → z.i ∉ R.paired →
    ∀ w s b, R.pending μ N w s b z.i T → R.pending μ N w s b z.j T → False
  outside : ∀ i ∈ late X, i ∉ R.paired →
    ¬hasLater X i T → ∀ w s b, R.pending μ N w s b i T →
    (W₀.policy h).owed P v₀ long w s i T b →
    X.ToRegular i T ∧ X.fulfills i T (Q T) b ∨
      (X.ToRegular i T ∧ X.entry i ∈ L.other)

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
