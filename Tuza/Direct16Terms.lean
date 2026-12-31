import Tuza.MultipleRow
import Tuza.Draft22Mixed
import Tuza.Direct16Safe

/-! ## §16. Permissions and prices determined before the cut

The long demand f has two basic contacts. The short demand g has
one, called A. When A has a spoke partner the other eligible contact
of its red is B. Incoming lists contain only paid requests, so a
contact already covered by a paired red is never counted in them. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow

/-- Exactly the multiple and many alternatives of the §20 partition.
The alternative with two additions and a spoke is treated as U₂. -/
def eligible16 : Prop :=
  (C.baseTriangles A.short).card = 2 → C.OnlySingles (X.entry i) A.short

def single16 := C.OnlySingles (X.entry i) A.short
abbrev x16 := (C.exteriorBases A.long).card
abbrev y16 := (C.exteriorBases A.short).card

def mates16 := (C.basicTriangles A.long).filter fun T =>
  ∃ r ∈ T, C.BasicKey A.short r

/-- Demands which accept incoming 9.75 transfers. -/
def receive16 : Finset (Edges V) :=
  if A.Linked then A.localContacts else
  if A.High then C.basicTriangles A.long else
  if ¬A.single16 ∧ A.y16 = 2 then A.mates16 else ∅

/-- Individual heads designations. -/
def ask16 : Finset (Edges V) :=
  if A.Linked then ∅ else
  if A.High then
    if A.y16 = 3 ∧ A.single16 then C.basicTriangles A.short else ∅
  else if A.single16 then A.localContacts
  else if A.y16 = 1 then C.basicTriangles A.long
  else C.basicTriangles A.long \ A.mates16

def limit16 (T : Edges V) : ℚ :=
  if A.single16 then
    if A.x16 + A.y16 ≤ 1 then 12 else
    if T ∈ C.basicTriangles A.short then (if A.x16 = 0 then 12 else 9)
    else if A.y16 = 2 then 9 else 43/4
  else if A.y16 = 2 ∨ T ∈ A.mates16 then 9 else 12

/-- When x = 1, y = 2 the two long designations are paid jointly. -/
def joint16 : Prop := A.x16 = 1 ∧ A.y16 = 2

abbrev Head16 (V : Type*) := Edges V → JointDraw V → Coin V → Prop

variable (gates : Head16 V) (debit : Edges V → ℚ)
    (I : Finset (Edges V))

def chance16 (G' : JointDraw V → Coin V → Prop) : ℚ :=
  𝔼 w, 𝔼 s, Credits.bit (G' w s)

def individual16 (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V) : ℚ :=
  X.designationFee i T false + debit T + 18 * chance16 (gates T)

def together16 (X : C.RegularIndex) (i : Fin (singleCount F)) (T R : Edges V) : ℚ :=
  individual16 gates debit X i T + individual16 gates debit X i R -
    9 * chance16 (fun w s => gates T w s ∧ gates R w s)

/-- The same price bounds allow either a transfer or a local random
payment. Regular orders are charged automatically at the enabled rate. -/
structure Terms16 : Prop where
  listed : I ⊆ A.receive16
  price : ∀ T ∈ A.ask16, individual16 gates debit X i T ≤ A.limit16 T
  pair : A.joint16 → ∀ T R, T ≠ R → C.basicTriangles A.long = {T,R} →
    together16 gates debit X i T R ≤ 31/2

/-- A receipt for a single row, before applying the shared §18 sheet.
The only externally protected contacts are specified basic contacts on
heads. Every paid incoming request has already been covered. -/
structure Receipt16 where
  site : C.TicketSite (X.entry i)
  roles : site.DuoRoles
  orders : X.Orders
  buy : JointDraw V → Coin V → C.MarkBuy
  tally : JointDraw V → Coin V → C.MarkTally
  bound : ∀ w s, C.MarkBound (buy w s) (tally w s) 21 4
  cost : (𝔼 w, 𝔼 s, C.tallyWeight (tally w s)) + X.totalOrders P orders +
    (site.fee : ℝ) + ((∑ T ∈ A.ask16, debit T : ℚ) : ℝ) ≤ 86 + 39/4 * I.card
  own : ∀ w s σ c, ∀ e ∈ buy w s true σ c, e ∈ X.entry i ∨ e ∉ extended G F
  cover : ∀ w s b σ c T e k, C.Incidence (X.entry i) T e k →
    ¬K.secured b σ c T → Disjoint T (buy w s b σ c) →
    site.Due T b c ∨ b = true ∧ T ∉ I ∧
      ((X.ToRegular i T ∧ X.fulfills i T orders b) ∨
       (¬ X.ToRegular i T ∧ (T ∈ A.receive16 ∨ T ∈ A.ask16 ∧ ¬ gates T w s)))

end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
