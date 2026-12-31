import Tuza.Direct20WireOrder

/-! ## §20. Calls paid on the global list and the free alternatives -/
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


open Draft14 Draft14.Direct20 Draft19
namespace Groups


open Credits.Priority (key)
open MultipleRow
namespace Stage20
variable {o : Offer} {t d k u n : Sym2 V}
    {j : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {q : ℚ} {P : X.Plans}

variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : X.Plans) (W₀ : Wire X) (z : Call X T)

include h in
theorem called_four (ht : T ∈ W₀.U) (a : C.scarceSites) (p r e : Sym2 V)
    (hr : W₀.Y.rate a = .C4) (J : C.PriorityJoin a.val (X.entry i) p e r)
    (he : T = {p,e,r}) (hl : i ∈ late X) : r ∈ W₀.reds a := by
  obtain ⟨j,hj⟩ := (X.mem _).mp J.left
  have hm : X.entry j ∈ X.mainGroup :=
    mem_union_right _ (mem_union_left _ (hj.symm ▸ a.property))
  let y : Call X T :=
    ⟨i,j,e,p,r,hl,(in_team X).mpr hm,by rw [hj]; exact J.flip,he.trans (insert_comm ..)⟩
  exact W₀.marked h y ht (a := a) hj (.inl (by rw [hr]; decide))

variable {A : Port X z.i T}

theorem paid_match (hw : A.wants) (ht : T ∈ W₀.U)
    (hp : A.legal (paid (routine (W₀.neighbor h T)).transfer)) :
    A.teamMatch W₀ h P := by
  refine ⟨_,hp,?_,?_,?_,?_⟩
  · exact (Rat.cast_nonneg (K := ℝ)).mp (W₀.bounds h T).1
  · rw [ite_eq_left hw]
    exact le_rfl
  · exact fun _ _ hd _ => False.elim (W₀.paid h z ht hd)
  exact fun a p r e hr J he _ => called_four h W₀ ht a p r e hr J he z.source

theorem free_match (hw : ¬A.wants) (x : Move V) (hp : A.legal x) (hf : x.fee = 0)
    (hh : ∀ w s, (W₀.policy h).refers P w z.i T → ¬C.Dispensable (X.entry z.i) T → x.gate w s)
    (hc : ∀ (a : C.scarceSites) p r e, W₀.Y.rate a = .C4 →
      C.PriorityJoin a.val (X.entry z.i) p e r → T = {p,e,r} →
      ¬C.Dispensable (X.entry z.i) T → False) : A.teamMatch W₀ h P := by
  exact ⟨x,hp,hf.ge,by rw [ite_eq_right hw,hf,Rat.cast_zero],
    hh,fun a p r e hr J he hd => False.elim (hc a p r e hr J he hd)⟩

include h hi in
theorem quote (D : C.DraftDuty (X.entry z.i) T o) (hd : Guard C (X.entry z.i) T o)
    (ht : T ∈ W₀.U) : (Port.quote o D hd : Port X z.i T).teamMatch W₀ h P := by
  apply paid_match h P W₀ z (A := .quote o D hd) trivial ht
  let u := (routine (W₀.neighbor h T)).transfer
  have hq : u ≤ o.price := (Rat.cast_le (K := ℝ)).mp
    (W₀.duty h hi z D (fun ho => hd ho _ _ _ _ z.joined z.eq))
  have hz : chance16 (paid (V := V) u).gate = 0 := noGate16 (fun _ _ => id)
  change (paid u).quote X z.i T o
  rw [Move.quote,hz]
  simpa [paid,designationFee,wire_no_reg16 h z rfl] using hq

include h hi in
theorem ask (D : X.MultipleRow z.i) (he : D.eligible16) (ht : T ∈ D.ask16)
    (hw : T ∈ D.wire16 → T ∈ W₀.U) :
    (Port.ask D he ht : Port X z.i T).teamMatch W₀ h P := by
  by_cases hu : T ∈ D.wire16
  · apply paid_match h P W₀ z (A := .ask D he ht) hu (hw hu)
    exact D.wire_paid16 h hi W₀ z rfl hu (fun _ _ hh => hh) rfl
  let x : Move V := ⟨0,fun w _ => (W₀.policy h).refers P w z.i T⟩
  refine free_match h P W₀ z hu x ?_ rfl (fun _ _ hm _ => hm) ?_
  · exact D.wire_unpaid16 h hi P W₀ z rfl ht hu (fun _ _ hh => hh) rfl
  intro a p r e hr J hT _
  have ht' := (congrArg (fun U => U ∈ D.ask16) (hT.trans (insert_comm ..))).mp ht
  have hp := (D.urgent16 h hi (W₀.policy h) J.flip (a := a) rfl (.inr hr) (.inl ht')).2
  exact hu (mem_filter.mpr ⟨ht,.inl ((congrArg (fun U => ¬ D.paired16 U)
    (hT.trans (insert_comm ..))).mpr hp)⟩)

include h hi in
theorem intake (D : X.MultipleRow z.i) (he : D.eligible16) (ht : T ∈ D.receive16) :
    (Port.intake D he ht : Port X z.i T).teamMatch W₀ h P := by
  refine free_match h P W₀ z (by exact id) blank (.inr ⟨rfl,fun _ _ => id⟩) rfl
    (fun _ _ hm _ => D.receive_refers16 h hi P (W₀.policy h) ht hm) ?_
  intro a p r e hr J hT _
  have ht' := (congrArg (fun U => U ∈ D.receive16) (hT.trans (insert_comm ..))).mp ht
  have ha := (D.urgent16 h hi (W₀.policy h) J.flip (a := a) rfl (.inr hr) (.inr ht')).1
  exact disjoint_left.mp (D.ask_receive16 h) ha ht'

end Stage20
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
