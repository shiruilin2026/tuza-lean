import Tuza.Direct20WireSpecial

/-! ## §22. Each active port against a priority team -/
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



theorem not_later20 (h : IsOptimal (triangles G) F) (z : Call X T) :
    ¬ hasLater X z.i T := by
  rintro ⟨j,hj,hn,hm⟩
  exact hn (z.source_unique h (mem_sdiff.mp hj).2 hm)

theorem no_contact20 (h : IsOptimal (triangles G) F) (z : Call X T) :
    ¬ contactLate X z.i f T := by
  rintro ⟨j,hj,g,r,J,he⟩
  refine not_later20 h z ⟨j,hj,fun hh =>
    (J.common h.feasible).ne (congrArg X.entry hh.symm),?_⟩
  exact not_disjoint_iff.mpr ⟨g,(congrArg (fun U => g ∈ U) he).mpr (by simp),J.second⟩

theorem match20 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (W₀ : Wire X) (z : Call X T) (A : Port X z.i T)
    (ha : A.active) (hw : A.wants → T ∈ W₀.U) : A.teamMatch W₀ h P := by
  cases A with
  | closed => exact False.elim ha
  | quote _ D hd => exact Stage20.quote h hi P W₀ z D hd (hw trivial)
  | ask D he ht => exact Stage20.ask h hi P W₀ z D he ht hw
  | intake D he ht => exact Stage20.intake h hi P W₀ z D he ht
  | special _ _ _ H ht => exact Stage20.special h hi P W₀ z H ht hw
  | spare hd hb =>
    exact Stage20.free_match h P W₀ z id blank (.inr ⟨rfl,fun _ _ => id⟩) rfl
      (fun _ _ _ hn => hn hd) (fun _ _ _ _ _ _ _ hn => hn hd)
  | giant _ _ ht | double _ ht _ => exact (no_contact20 h z ht).elim

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
