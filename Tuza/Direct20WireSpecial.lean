import Tuza.Direct20WireFree

/-! ## §§17 and 20. The exceptional long designation on the common draw -/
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

include h hi in
theorem special_no_four (A : Exceptional C (X.entry i) f t q)
    (ht : T ∈ Direct17.special C f t) (a : C.scarceSites) (p r e : Sym2 V)
    (hr : W₀.Y.rate a = .C4) (J : C.PriorityJoin a.val (X.entry i) p e r)
    (he : T = {p,e,r}) : False := by
  obtain ⟨j,hj⟩ := (X.mem _).mp J.left
  rw [←hj] at J
  obtain ⟨rfl,rfl⟩ := Stage16.special h J A (he ▸ ht)
  rw [hj] at J
  exact A.not_rigid h J.flip (W₀.large_rigid h hi J (.inr hr))

include h hi in
theorem special (A : Exceptional C (X.entry z.i) f t q)
    (ht : T ∈ Direct17.special C f t)
    (hw : (q ≠ 0 ∧ ∀ y : Call X T, X.entry y.j ∈ X.shortMembers) → T ∈ W₀.U) :
    (Port.special f t q A ht : Port X z.i T).teamMatch W₀ h P := by
  have hx : ({z.f,z.e,z.r} : Edges V) ∈ Direct17.special C f t :=
    (congrArg (fun U => U ∈ Direct17.special C f t) (z.eq.trans (insert_comm ..))).mp ht
  obtain ⟨he,hr⟩ := Stage16.special h z.joined.flip A hx
  subst f t
  have hn := wire_no_reg16 h z rfl
  by_cases hu : q ≠ 0 ∧ ∀ y : Call X T, X.entry y.j ∈ X.shortMembers
  · apply paid_match h P W₀ z (A := .special z.e z.r q A ht) hu (hw hu)
    have hq := (exceptional_geometry h hi A z.joined).choose_spec.2.2 hu.1
    refine .inr ⟨?_,fun _ _ => id⟩
    change (if X.ToRegular z.i T then q else 0) + (routine (W₀.neighbor h T)).transfer ≤ q
    rw [ite_eq_right hn,zero_add,hq,W₀.price_K h z (hu.2 z)]
    split <;> norm_num [routine]
  have hne : z.e ≠ z.f := fun he => disjoint_left.mp (z.joined.separate h.feasible)
    z.joined.first (he.symm ▸ z.joined.second)
  refine free_match h P W₀ z hu (wins z.e z.f) (special_wins hn hne) rfl ?_
    (fun a p r e hr J hT _ => special_no_four h hi W₀ A ht a p r e hr J hT)
  intro w s hd _
  have hk : q ≠ 0 → X.entry z.j ∉ X.shortMembers :=
    fun hq hm => hu ⟨hq,fun y => (Call.unique h z y) ▸ hm⟩
  have hd' := (congrArg (fun U => (W₀.policy h).refers P w z.i U)
    (z.eq.trans (insert_comm ..))).mp hd
  have hl := exceptional_order h hi (W₀.policy h) A z.joined z.source hk hd'
  exact lt_of_le_of_ne (le_of_not_gt hl)
    (fun he => hne.symm (Credits.Priority.key_injective w.1 he))

end Stage20
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
