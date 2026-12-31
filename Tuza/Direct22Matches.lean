import Tuza.Direct22Active

/-! ## §22. Matching an individual contact with each list of other ends -/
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


def Port.short (A : Port X i T) (m : Mode) (j : Fin (singleCount F)) :=
  ∃ (x : Move V) (N : Tuza.Requests.Neighbor),
    A.legal x ∧ N ≠ .priorityC false ∧
    (∀ Z : Draft19.Batch.Link C, Z.source = X.entry j → Z.contact = T →
      needsE N → ∀ k, C.BasicKey Z.other k → k = Z.red) ∧
    0 ≤ x.fee + (m.rule N).transfer ∧
    ∀ w s, x.gate w s ∨ (m.rule N).policy.granted true (s T)

def Port.medium (A : Port X i T) (f g : Sym2 V) :=
  ∃ x : Move V, A.legal x ∧ x.fee = 0 ∧
    ∀ w s, key w.1 g < key w.1 f → x.gate w s

def Port.wants (A : Port X i T) : Prop :=
  match A with
  | .quote .. => True
  | .ask A _ _ => T ∈ A.wire16
  | .special _ _ q _ _ => q ≠ 0 ∧ ∀ z : Call X T, X.entry z.j ∈ X.shortMembers
  | _ => False

def Port.teamMatch (A : Port X i T) (W₀ : Wire X) (h : IsOptimal (triangles G) F) (P : X.Plans) :=
  ∃ x : Move V, A.legal x ∧ 0 ≤ x.fee ∧
    (if A.wants then W₀.charge h T else 0) ≤ (x.fee : ℝ) ∧
    (∀ w s, (W₀.policy h).refers P w i T → ¬C.Dispensable (X.entry i) T → x.gate w s) ∧
    ∀ (a : C.scarceSites) p r e, W₀.Y.rate a = .C4 →
      C.PriorityJoin a.val (X.entry i) p e r → T = {p,e,r} →
      ¬C.Dispensable (X.entry i) T → r ∈ W₀.reds a

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
