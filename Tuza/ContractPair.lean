import Tuza.Contracts
import Tuza.TicketPairPay

/-! # Splitting a common short request after inspecting both additions -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


open Credits (bit)

variable {E H J : Event V}

def spareGate (b d : Bool) (T : ContactIndex V) : Gate (ContactIndex V) :=
  fun t s => t = b ∧ issued .mutual d T b s

theorem spare_units (b d : Bool) (T : ContactIndex V) :
    units (spareGate b d T) = if b then 36 else 22 := by
  have h : (𝔼 s : Draw (ContactIndex V), bit (issued .mutual d T b s)) = 1/2 :=
    (draw_mean T (fun t => bit (allow .mutual d b t))).trans (allow_mean .mutual d b)
  unfold units
  rw [branches (fun t => 𝔼 s, bit (spareGate b d T t s))]
  cases b <;> norm_num [spareGate,h]

def pairedPay (T : ContactIndex V) (E H J : Event V) (d : Bool) (r : Sym2 V) : SplitPurchase V :=
  let Y := Tuza.Requests.buy (fun b s c => spareGate true d T b s ∧ E c) r
  let Z := Tuza.Requests.buy (fun b _ c => b = false ∧ H c) r
  let R := Tuza.Requests.buy (fun b s c => spareGate false d T b s ∧ (E c ∧ ¬H c) ∧ ¬J c) r
  fun b s c => Y b s c ∪ Z b s c ∪ R b s c

def pairedDuty (T : ContactIndex V) (H J : Event V) (d : Bool)
    (s : Draw (ContactIndex V)) (b : Bool) (c : V → Bool) :=
  if b then issued .mutual d T true s else H c ∨ (¬J c ∧ issued .mutual d T false s)

theorem shares_duty (T : ContactIndex V) (H J : Event V) (d : Bool)
    (s : Draw (ContactIndex V)) (b : Bool) (c : V → Bool) :
    pairedDuty T H J d s b c ∨ pairedDuty T J H (!d) s b c := by
  cases b <;> simp [pairedDuty,issued,mutual_exclusive] <;> tauto

theorem paired_amount (T : ContactIndex V) (d : Bool) (r : Sym2 V)
    (he : mass E = 1/4) (hh : mass H = 1/4)
    (hn : mass (fun c => (E c ∧ ¬ H c) ∧ ¬J c) ≤ 1/16) :
    Tuza.Requests.bill (pairedPay T E H J d r) ≤ 171/8 := by
  let Y : SplitPurchase V := Tuza.Requests.buy (fun b s c => spareGate true d T b s ∧ E c) r
  let Z : SplitPurchase V := Tuza.Requests.buy (fun b _ c => b = false ∧ H c) r
  let R : SplitPurchase V :=
    Tuza.Requests.buy (fun b s c => spareGate false d T b s ∧ (E c ∧ ¬H c) ∧ ¬J c) r
  have hy : Tuza.Requests.bill Y = 9 := by
    unfold Y
    rw [bill_buy,gate_bill,spare_units,he]
    norm_num
  have hz : Tuza.Requests.bill Z = 11 := by
    unfold Z
    rw [bill_buy,gate_bill (fun b _ => b = false),hh,units]
    rw [branches (fun b => 𝔼 _s : Draw (ContactIndex V), bit (b = false))]
    norm_num
  have hr : Tuza.Requests.bill R ≤ 22/16 := by
    unfold R
    rw [bill_buy,gate_bill,spare_units]
    norm_num
    linarith only [hn]
  exact (bill_union (fun b s c => Y b s c ∪ Z b s c) R).trans
    (by linarith only [bill_union Y Z,hy,hz,hr])

end
end Tuza.ColorPlan.RegularIndex

