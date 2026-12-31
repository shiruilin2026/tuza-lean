import Tuza.MultipleHighOrders
import Tuza.ContractFee

/-! # Unrequested heads after sponsored contacts are removed (§16) -/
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



theorem TicketSite.DuoRoles.net_cap {R : C.TicketSite S} (H : R.DuoRoles) :
    R.netFee ≤ R.contacts.card * (13/2) := by
  have hh : R.netFee ≤ ∑ _j : R.contacts, (13/2 : ℚ) := by
    unfold TicketSite.netFee TicketSite.fee TicketSite.lightCount
    rw [mul_sum,←sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rcases (H j).1 with h|h <;> norm_num [h,TicketRole.rate]
  simpa using hh


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}


variable (M : Contract C)

def offHead (E : Finset (Edges V)) (b : Bool) (T : Edges V) : Prop :=
  b = true ∧ T ∈ E ∧ ¬X.SponsoredHead D M T

def oneDue (i : Fin (singleCount F)) (T : Edges V) : ℚ :=
  if X.SponsoredHead D M T then 0 else X.onePrice D L i T

def pairDue (i : Fin (singleCount F)) (T R : Edges V) : ℚ :=
  if X.SponsoredHead D M T ∨ X.SponsoredHead D M R then X.oneDue D L M i T + X.oneDue D L M i R
  else X.pairPrice D L i T R

theorem partial_restrict {U' : Bool → Edges V → Prop} {p : ℝ}
    (H : X.PartialBill K P D L i U p) (hd : ∀ b T, U' b T → U b T) :
    X.PartialBill K P D L i U' p := by
  obtain ⟨Q,A,hq,ha⟩ := H
  exact ⟨Q,A,hq,fun w b σ c s T e k I hd' hu hh ht => ha w b σ c s T e k I hd' hu hh (hd b T ht)⟩

include h hinj in
theorem one_due (hf : f ∈ X.entry i) (ht : T ∈ C.basicTriangles f)
    (hs : SinglePartner F (X.entry i) T) :
    X.PartialBill K P D L i (X.offHead D M {T}) (↑(X.oneDue D L M i T) : ℝ) := by
  unfold oneDue
  by_cases hh : X.SponsoredHead D M T
  · rw [ite_eq_left hh,Rat.cast_zero]
    refine X.partial_restrict K P D L (X.empty_bill K P D L i) ?_
    rintro b U ⟨_,hu,hn⟩
    exact hn ((mem_singleton.mp hu).symm ▸ hh)
  rw [ite_eq_right hh]
  exact X.partial_restrict K P D L (X.one_charged h hinj K P D L ht hf hs)
    fun _ _ h => ⟨h.1,mem_singleton.mp h.2.1⟩

include h hinj in
theorem pair_due {A B : Event V} (hf : f ∈ X.entry i) (ht : T ∈ C.basicTriangles f)
    (hr : R ∈ C.basicTriangles f) (hs : C.OnlySingles (X.entry i) f)
    (H : C.PaymentPair T R f A B) :
    X.PartialBill K P D L i (X.offHead D M {T,R}) (↑(X.pairDue D L M i T R) : ℝ) := by
  unfold pairDue
  split
  · rw [Rat.cast_add]
    refine X.partial_restrict K P D L (X.join_bill K P D L
      (X.one_due h hinj K P D L M hf ht (hs _ ht))
      (X.one_due h hinj K P D L M hf hr (hs _ hr))) ?_
    rintro b U ⟨hb,hu,hn⟩
    exact (mem_insert.mp hu).imp (fun he => ⟨hb,mem_singleton.mpr he,hn⟩)
      (fun he => ⟨hb,he,hn⟩)
  exact X.partial_restrict K P D L (X.pair_charged h hinj K P D L H (hs _ ht) (hs _ hr))
    fun _ _ h => ⟨h.1,h.2.1⟩

end RegularIndex
end
end Tuza.ColorPlan
