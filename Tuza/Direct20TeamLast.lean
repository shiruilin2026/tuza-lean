import Tuza.Direct22At

/-! ## §22. The final request against a priority site

The sender of a final request incurs no transfer. If the priority
site could leave the incidence uncovered on heads, the final request
has permission on all heads. -/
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
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups

namespace Registry
variable {L : Groups X} {w : JointDraw V} {s : Coin V}

namespace Team
variable (R : Registry L) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (P : X.Plans) (W₀ : Wire X)
    (v₀ : JointDraw V → Supply F) (long : Fin (singleCount F) → Edges V → Prop)
    (z : Call X T)


theorem last_request (hm : (W₀.policy h).refers P w z.i T) (t : Fin 72) :
    (Mode.last.rule (W₀.neighbor h T)).policy.granted true t := by
  have hh := ((W₀.policy h).same h z.joined.flip (w := w) (P := P)
    (by rw [insert_comm,←z.eq]; exact hm)).2
  rcases mem_union.mp z.main with hy|hs
  · have hf : z.f = W₀.long (X.entry z.j) := ((W₀.policy h).fan_miss hy hh).1
    rw [W₀.price_fan h z hy,ite_eq_left hf]
    exact t.isLt
  rcases mem_union.mp hs with ha|hk
  · let a : C.scarceSites := ⟨_,ha⟩
    obtain ⟨_,_,hn⟩ := (W₀.policy h).scarce (a := a) hh
    have hd : W₀.Y.rate a ≠ .direct := by
      intro hd
      rw [Direct20.Policy.duty,ScarceTable.obligation,
        show (W₀.policy h).Y.rate a = .direct from hd,ScarceRate.demand] at hn
      exact hn trivial
    have hact : W₀.active a T := by
      by_cases hq : W₀.Y.rate a = .split
      case neg => exact .inl hq
      refine .inr (by_contra fun hnd => hn ?_)
      rw [Direct20.Policy.duty,ScarceTable.obligation,
        show (W₀.policy h).Y.rate a = .split from hq,ScarceRate.demand,insert_comm,←z.eq]
      exact .inl hnd
    rw [W₀.price_scarce h z (a := a) rfl,ite_eq_left hact]
    cases hq : W₀.Y.rate a
    · exact False.elim (hd hq)
    all_goals exact t.isLt
  have hf : z.f = W₀.L.long (X.entry z.j) := ((W₀.policy h).short hk hh).2.1
  rw [W₀.price_K h z hk,ite_eq_left hf]
  exact t.isLt

theorem other_price {m : Mode} (hn : m ≠ .last) :
    ((m.rule (W₀.neighbor h T)).transfer : ℝ) = W₀.charge h T := by
  cases m with
  | prime => exact W₀.restricted_price h T
  | usual => rfl
  | last => contradiction

theorem sent_value :
    0 ≤ L.grant (fun _ => W₀.neighbor h T) T := by
  unfold grant
  split
  case isFalse => exact le_rfl
  by_cases hn : L.how T = .last
  · rw [hn]
    rcases W₀.kind h T with he|he|he|⟨a,he⟩ <;> rw [he]
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    cases W₀.Y.rate a <;> exact le_rfl
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [other_price h W₀ hn]
  exact (W₀.bounds h T).1

end Team
end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
