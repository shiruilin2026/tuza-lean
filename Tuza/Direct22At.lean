import Tuza.Direct22Pending
import Tuza.Direct15Supply
import Tuza.Direct16Deal
import Tuza.Direct20WireMatch
/-! ## §22. The data to choose separately at each contact -/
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
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

variable (R : Registry L) (h : IsOptimal (triangles G) F) (P : X.Plans) (W₀ : Wire X)
    (v₀ : JointDraw V → Supply F) (long : Fin (singleCount F) → Edges V → Prop)

structure AtContact (T : Edges V) (x : L.other → Move V) (N : Tuza.Requests.Neighbor)
    (Q : X.Orders) : Prop where
  legal : ∀ a, ((R.row a).port T).legal (x a)
  bound : R.massBound W₀ (fun a _ => x a) h (fun _ => N) P (fun _ => Q) T
  safe : R.Guards (fun a _ => x a) (fun _ => N) h P W₀ v₀ long (fun _ => Q) T
  four : ∀ a, ((R.row a).port T).active → ∀ (d : C.scarceSites) p r e,
    W₀.Y.rate d = .C4 → C.PriorityJoin d.val (X.entry (L.siteNo a)) p e r →
    T = {p,e,r} → ¬C.Dispensable (X.entry (L.siteNo a)) T → r ∈ W₀.reds d
  team : Nonempty (Call X T) → N = W₀.neighbor h T ∧ ∀ a, 0 ≤ (x a).fee
  valid : ¬ Nonempty (Call X T) → ∀ i, L.Sends (X.entry i) T .prime →
    N ≠ .priorityC false ∧
    ∀ Z : Batch.Link C, Z.source = X.entry i → Z.contact = T →
      needsE N → ∀ k, C.BasicKey Z.other k → k = Z.red

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
