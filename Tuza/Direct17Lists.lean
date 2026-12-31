import Tuza.Direct17Order

/-! ## §17. The common list for the shared-tip row -/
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

open Direct17 (special unserved limit works)
namespace SharedRow
variable {q₀ : ℚ} {D₁ : Finset (Edges V)} {μ : Moves V}

structure List (X : C.RegularIndex) (i : Fin (singleCount F)) (f t : Sym2 V)
    (q₀ : ℚ) (D₁ : Finset (Edges V)) : Prop where
  first : f ∈ X.entry i
  separate : Disjoint (C.basicTriangles f) D₁
  exceptional : ∀ T ∈ Direct17.special C f t, Exceptional C (X.entry i) f t q₀
  others : ∀ T ∈ C.basicTriangles f, T ∉ Direct17.special C f t → C.Dispensable (X.entry i) T
  short : ∀ T ∈ D₁, C.DraftDuty (X.entry i) T .relaxed

variable (B : List X i f t q₀ D₁)

def List.row (B : List X i f t q₀ D₁) (T : Edges V) : Port X i T :=
  if ht : T ∈ special C f t then
    .special f t q₀ (B.exceptional _ ht) ht
  else if hl : T ∈ C.basicTriangles f then
    .spare (B.others _ hl ht) ⟨_,B.first,hl⟩
  else if hs : T ∈ D₁ then
    .quote .relaxed (B.short _ hs) (fun ho => False.elim (by contradiction))
  else .closed

def inbox (C : ColorPlan G F) (f t : Sym2 V) (μ : Moves V) :=
  (C.basicTriangles f \ special C f t).filter fun T => (μ T).fee < 0

def fee (X : C.RegularIndex) (i : Fin (singleCount F)) (D₁ : Finset (Edges V))
    (q₀ : ℚ) (T : Edges V) :=
  if T ∈ D₁ then X.designationFee i T false else if X.ToRegular i T then q₀ else 0

def net (X : C.RegularIndex) (i : Fin (singleCount F)) (D₁ : Finset (Edges V))
    (q₀ : ℚ) (μ : Moves V) (T : Edges V) := fee X i D₁ q₀ T + (μ T).fee
def gates (μ : Moves V) : Head16 V := fun T => (μ T).gate

def List.ok (B : List X i f t q₀ D₁) (μ : Moves V) := ∀ T, (B.row T).legal (μ T)

variable (hm : B.ok μ)
include hm
theorem feasible_R (ht : T ∈ special C f t) :
    works (gates μ) (net X i D₁ q₀ μ) q₀ T := by
  have hz := hm T
  rw [List.row,dite_eq_left ht] at hz
  have hx := disjoint_left.mp B.separate (mem_filter.mp ht).1
  simp only [works,gates,net,fee,ite_eq_right hx]
  exact hz

theorem feasible_A (ht : T ∈ D₁) : price (gates μ) (net X i D₁ q₀ μ) T ≤ 12 := by
  have hz := hm T
  have hx := disjoint_right.mp B.separate ht
  have hy : T ∉ special C f t := fun hh => hx (mem_filter.mp hh).1
  rw [List.row,dite_eq_right hy,dite_eq_right hx,dite_eq_left ht] at hz
  have hp : (μ T).quote X i T .relaxed := hz
  norm_num [price,gates,net,fee,ht,Move.quote,Offer.price,Offer.units] at hp ⊢
  exact hp

theorem accepts (ht : T ∈ C.basicTriangles f) (hn : T ∉ special C f t) :
    (μ T).accepts (39/4) := by
  have hz := hm T
  rw [List.row,dite_eq_right hn,dite_eq_left ht] at hz
  exact hz

omit hm in
theorem active (ht : T ∈ C.basicTriangles f ∨ T ∈ D₁) : (B.row T).active := by
  unfold List.row
  split_ifs <;> first | exact trivial | tauto

end SharedRow
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
