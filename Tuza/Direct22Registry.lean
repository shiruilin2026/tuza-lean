import Tuza.Direct22Matches

/-! ## §22. The remaining row indices, their P entries and their K prepayments -/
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

theorem find (L : Groups X) (a : L.other) :
    ∃ i ∈ late X, X.entry i = a.val := by
  apply mem_image.mp
  rw [L.total]
  exact mem_union_right _ (mem_union_left _ (mem_union_left _ a.property))

def siteNo (L : Groups X) (a : L.other) := Classical.choose (L.find a)

theorem siteLate (L : Groups X) (a : L.other) : L.siteNo a ∈ late X :=
  (Classical.choose_spec (L.find a)).1

@[simp] theorem siteEntry (L : Groups X) (a : L.other) : X.entry (L.siteNo a) = a.val :=
  (Classical.choose_spec (L.find a)).2

theorem siteInj (L : Groups X) : Function.Injective L.siteNo := by
  intro a b he
  exact Subtype.ext (by simpa using congrArg X.entry he)

structure Registry (L : Groups X) where
  row : ∀ a : L.other, Description X (L.siteNo a)

namespace Registry
variable (R : Registry L)

def works (h : IsOptimal (triangles G) F) (K : C.BlockKit) (P : X.Plans) :=
  ∀ a, Feasible h K P (R.row a)

def paired := (univ.filter fun a => (R.row a).paired).image L.siteNo

theorem paired_late : R.paired ⊆ late X := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact L.siteLate a

@[simp] theorem sitePaired (a : L.other) : L.siteNo a ∈ R.paired ↔ (R.row a).paired := by
  simp [paired,L.siteInj.eq_iff]

def needed (T : Edges V) :=
  ((L.sent T ∧ L.how T ≠ .last) ∨ ∃ a, ((R.row a).port T).wants) ∧ Nonempty (Call X T)
def calls := univ.filter R.needed

variable (W₀ : Wire X) (μ : L.other → Moves V)
def pre := univ.biUnion fun a => (R.row a).list W₀ (μ a)
def volume (μ : L.other → Moves V) (T : Edges V) := ((∑ a, (μ a T).fee : ℚ) : ℝ)

def massBound (h : IsOptimal (triangles G) F) (N : Edges V → Tuza.Requests.Neighbor)
    (P : X.Plans) (Q : Edges V → X.Orders) (T : Edges V) :=
  X.totalOrders P (Q T) + (if T ∈ R.calls then W₀.charge h T else 0) ≤
    volume (L := L) μ T + (L.grant N T : ℝ)

def combine (X : C.RegularIndex) (M : L.other → X.Orders) (Q : Edges V → X.Orders) :=
  Draft14.merge X (X.combineOrders M) (X.combineOrders Q)

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
