import Tuza.Direct22Port

/-! ## §§15–17, 21. Prices and permissions required at each end -/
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

def Shared (X : C.RegularIndex) (i : Fin (singleCount F)) (f r : Sym2 V) : Prop :=
  ∀ e m r' a u p q d t, C.Giant (X.entry i) f e m a r' u →
    C.SideBase (X.entry i) f p q d t → t ∉ extended G F → r' = r ∨ t = r

def priority (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V)
    (f : Sym2 V) (B : Move V) (giant : Bool) :=
  ∀ j ∈ late X, ∀ g r, C.PriorityJoin (X.entry i) (X.entry j) f g r →
    T = {f,g,r} → ∀ w s, B.gate w s →
      key w.1 g < key w.1 f ∧ (giant = true → X.AddedReceiver j g r ∨ Shared X i f r)

def Move.accepts (B : Move V) (p : ℚ) :=
  B.fee ≤ -p ∨ B.fee = 0 ∧ ∀ w s, ¬ B.gate w s

def Move.quote (B : Move V) (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V)
    (o : Offer) := X.designationFee i T false + B.fee + 18 * chance16 B.gate ≤ o.price

def Move.ask (B : Move V) (A : X.MultipleRow i) (T : Edges V) :=
  A.Offer16 (fun _ => B.gate) (fun _ => B.fee) T

def Move.exceptional (B : Move V) (X : C.RegularIndex) (i : Fin (singleCount F))
    (T : Edges V) (q : ℚ) :=
  Direct17.works (fun _ => B.gate)
    (fun _ => (if X.ToRegular i T then q else 0) + B.fee) q T

def Port.legal (A : Port X i T) (B : Move V) : Prop :=
  match A with
  | .closed => B.fee = 0
  | .quote o _ _ => B.quote X i T o
  | .ask A _ _ => B.ask A T
  | .intake _ _ _ | .spare _ _ => B.accepts (39/4)
  | .special _ _ q _ _ => B.exceptional X i T q
  | .giant f _ _ => B.fee ≤ -(17/2) ∨ B.fee = 0 ∧ priority X i T f B true
  | .double f _ _ => B.fee = 0 ∧ (priority X i T f B false ∨
      ∀ w s, B.gate w s → 39 ≤ (s T).val)


end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
