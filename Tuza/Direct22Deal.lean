import Tuza.Direct22Move

/-! ## §22. Compatibility at an exterior contact on two later rows -/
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

def Deal (A : Port X i T) (B : Port X i' T) :=
  ∃ x y : Move V, A.legal x ∧ B.legal y ∧ 0 ≤ x.fee + y.fee ∧
    ∀ w s, x.gate w s ∨ y.gate w s

theorem Deal.swap {A : Port X i T} {B : Port X i' T} (H : Deal A B) : Deal B A := by
  obtain ⟨x,y,hx,hy,hp,hw⟩ := H
  exact ⟨y,x,hy,hx,by rwa [add_comm],fun w s => (hw w s).symm⟩

def Port.is16 (A : Port X i T) : Prop :=
  match A with
  | .ask .. | .intake .. => True
  | _ => False

def Port.is15 (A : Port X i T) : Prop :=
  match A with
  | .giant .. | .double .. => True
  | _ => False

def Port.is17 (A : Port X i T) : Prop :=
  match A with
  | .special .. => True
  | _ => False

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
