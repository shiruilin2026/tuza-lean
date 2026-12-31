import Tuza.Direct22Assemble

/-! ## §22. Local choices imply the counted payment of the manuscript. -/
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


def realized (h : IsOptimal (triangles G) F) (X : C.RegularIndex)
    (K : C.BlockKit) (P : X.Plans) : Prop :=
  ∀ long, validLong X long →
    ∃ (L : Groups X) (W₀ : Wire X), ∃ N O q v₀ M, L.Choices W₀ h K P N O q long v₀ M

theorem payment (hi : C.DistinctInputs) (H : realized h X K P) :
    counted X K P 21 18 := by
  rw [show (18 : ℝ) = 2 + 16 by norm_num]
  apply Direct20.complete (d := 21) h hi
  intro long hl
  obtain ⟨L,W₀,N,O,q,v₀,M,H⟩ := H long hl
  exact ⟨_,L.assemble W₀ h K P N O q long v₀ M hi H⟩

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
