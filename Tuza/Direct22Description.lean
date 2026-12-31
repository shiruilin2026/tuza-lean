import Tuza.Direct22Deal

/-! ## §22. Interface shared by the row calculations

A description is chosen before the tags of long M and before the
random draw. Its K list can depend only on the incoming transfers.
A realization uses a fixed set of regular orders. -/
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

abbrev Moves (V : Type v) := Edges V → Move V
abbrev Ledger (V : Type v) := Edges V → ℚ

def movesCost (μ : Moves V) : ℝ := ((∑ T, (μ T).fee : ℚ) : ℝ)

def prepCost (W₀ : Wire X) (I : Finset (Edges V)) : ℝ :=
  ((∑ S ∈ I, C.priceK S (W₀.L.long S) (W₀.L.short S) : ℚ) : ℝ)

structure Description (X : C.RegularIndex) (i : Fin (singleCount F)) where
  port : ∀ T, Port X i T
  paired : Prop
  off : paired → ∀ T, ¬(port T).active
  prep : ∀ (L : C.KLabels X.shortMembers), ShortGrouping X.shortMembers L.red L.spoke →
    Ledger V → Finset (Edges V)

def simple (A : ∀ T, Port X i T) : Description X i :=
  ⟨A,False,by simp,fun _ _ _ => ∅⟩

def Description.list (A : Description X i) (W₀ : Wire X) (μ : Moves V) :=
  A.prep W₀.L W₀.M (fun T => min (μ T).fee 0)

def hasLater (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V) :=
  ∃ j ∈ late X, j ≠ i ∧ ¬Disjoint T (X.entry j)

open Direct15 (AgainstM)
variable (A₀ : Description X i) (h : IsOptimal (triangles G) F) (K : C.BlockKit) (P : X.Plans)
    (W₀ : Wire X) (E : Finset (Fin (singleCount F))) (μ : Moves V)
    (v₀ : JointDraw V → Supply F) (long : Fin (singleCount F) → Edges V → Prop)

structure Local (O : Omission V) (q : ℝ) (Q : X.Orders) : Prop where
  pay : Nonempty (Pay.{v,v} K (X.entry i) O q)
  cost : q + X.totalOrders P Q + prepCost W₀ (A₀.list W₀ μ) + movesCost μ ≤ 86
  regular : ∀ w s b T, O w s b T → X.ToRegular i T → X.fulfills i T Q b
  paired : i ∈ E → ∀ w s b T, O w s b T →
    ∃ f g r, ∃ R : Direct15.Pair.Receipt X P (early X) E i f g r, Direct15.Pair.omitP R w s b T
  heads : i ∉ E → ∀ w s b T, O w s b T → b = true
  unpaid : i ∉ E → ∀ w s b T, O w s b T → ¬X.ToRegular i T →
    ((W₀.policy h).owed P v₀ long w s i T b ∨ hasLater X i T) →
      (A₀.port T).active ∧ ¬ (μ T).gate w s
  four : ∀ (a : C.scarceSites) p r e, W₀.Y.rate a = .C4 →
    C.PriorityJoin a.val (X.entry i) p e r → ¬C.Dispensable (X.entry i) {p,e,r} →
    ∀ w s, O w s true {p,e,r} → (A₀.port {p,e,r}).active

def Feasible (h : IsOptimal (triangles G) F) (K : C.BlockKit) (P : X.Plans)
    (A : Description X i) :=
  ∀ (W₀ : Wire X) (E : Finset (Fin (singleCount F))) (μ : Moves V)
    (v₀ : JointDraw V → Supply F) (long : Fin (singleCount F) → Edges V → Prop),
    E ⊆ late X → (i ∈ E ↔ A.paired) → validLong X long →
    (∀ f, AgainstM X v₀ i f) → A.list W₀ μ ⊆ W₀.pre →
    (∀ T, (A.port T).legal (μ T)) →
    ∃ O q Q, Local A h K P W₀ E μ v₀ long O q Q

def Available (h : IsOptimal (triangles G) F) (K : C.BlockKit) (P : X.Plans)
    (i : Fin (singleCount F)) :=
  ∃ A : Description X i, Feasible h K P A

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
