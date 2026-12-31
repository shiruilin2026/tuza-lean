import Tuza.Direct20WireDifferent
import Tuza.Direct22Move
import Tuza.Direct22Quoted

/-! ## §22. From funded individual rows to the common payment

Each request becomes a quoted port with its own guarded allowance.
Reserve the regular orders before charging activation and receipt fees. -/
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

variable (L : DraftRow K (X.entry i))

def quotePort (T : Edges V) : Port X i T :=
  if hT : T ∈ L.requests then
    .quote (L.offerAt T) (L.duties T hT).adjusted
      (fun ho _ _ _ _ J ht => L.guardedAt J ht ho)
  else .closed

theorem quotePort_active : (quotePort L T).active ↔ T ∈ L.requests := by
  by_cases ht : T ∈ L.requests <;> simp [quotePort,Port.active,ht]

theorem quotePort_legal (B : Move V) (ht : T ∈ L.requests) :
    (quotePort L T).legal B ↔ B.quote X i T (L.offerAt T) := by
  simp [quotePort,ht,Port.legal]

variable (M : Edges V → Move V)

theorem quote_moves (h : IsOptimal (triangles G) F) (H : L.Funded)
    (hm : ∀ T, (quotePort L T).legal (M T)) :
    Nonempty (Pay.{v,j} K (X.entry i) (opening L.requests (fun T => (M T).gate))
      (86 - ((∑ T ∈ L.requests, (X.designationFee i T false + (M T).fee) : ℚ) : ℝ))) := by
  apply quoted (fun T => (M T).gate) (fun T => X.designationFee i T false + (M T).fee)
    L.requests h (L.plan H) _ (L.short.trans (by decide))
  · exact sum_le_sum fun T ht => (quotePort_legal L _ ht).mp (hm T)
  intro T ht
  obtain ⟨e,he,hT,_⟩ := (L.duties T ht).duty.basic
  exact ⟨e,he,hT⟩

theorem quote_receipt (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (P : X.Plans)
    (H : L.Funded) (hm : ∀ T, (quotePort L T).legal (M T)) :
    ∃ (q : ℝ) (Q : X.Orders),
      Nonempty (Pay.{v,j} K (X.entry i) (opening L.requests (fun T => (M T).gate)) q) ∧
      q + X.totalOrders P Q + ((∑ T ∈ L.requests, (M T).fee : ℚ) : ℝ) ≤ 86 ∧
      ∀ T ∈ L.requests, X.fulfills i T Q true := by
  choose q hq hh using fun T : L.requests => X.designation_order h hi P i T false
  refine ⟨_,X.combineOrders q,quote_moves L M h H hm,?_,?_⟩
  · have hp : X.totalOrders P (X.combineOrders q) ≤
        ((∑ T ∈ L.requests, X.designationFee i T false : ℚ) : ℝ) := by
      refine (X.combineOrders_price P q).trans ?_
      rw [←sum_attach L.requests (fun T => X.designationFee i T false),Rat.cast_sum]
      exact sum_le_sum fun T _ => hq T
    rw [sum_add_distrib,Rat.cast_add]
    linarith
  intro T ht
  exact X.fulfill_lift (B := q) ⟨T,ht⟩ (hh ⟨T,ht⟩ true (.inr rfl))

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
