import Tuza.Direct20TeamLast

/-! ## §22. The individual ports and the sender credit at a priority contact -/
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


structure Term (A : Port X i T) (x : Move V) : Prop where
  legal : A.legal x
  pos : 0 ≤ x.fee
  price : (if A.wants then W₀.charge h T else 0) ≤ (x.fee : ℝ)
  active : A.active →
    (∀ w s, (W₀.policy h).refers P w i T → ¬C.Dispensable (X.entry i) T → x.gate w s) ∧
    ∀ (a : C.scarceSites) p r e, W₀.Y.rate a = .C4 →
      C.PriorityJoin a.val (X.entry i) p e r → T = {p,e,r} →
      ¬C.Dispensable (X.entry i) T → r ∈ W₀.reds a

include hi z in
theorem term (A : Port X i T) (hl : i ∈ late X)
    (hw : A.wants → T ∈ W₀.U) : ∃ x, Term h P W₀ A x := by
  by_cases ha : A.active
  · obtain ⟨y,hy⟩ := Port.ends h hi ha
    have he : i = z.i := z.source_unique h (mem_sdiff.mp hl).2 (hy ▸ y.meet)
    subst he
    obtain ⟨x,hx,hp,hc,hh⟩ := match20 h hi P W₀ z A ha hw
    exact ⟨x,hx,hp,hc,fun _ => hh⟩
  have he : A = .closed := by cases A <;> simp [Port.active] at ha ⊢
  subst A
  exact ⟨blank,rfl,le_rfl,by simp [Port.wants,blank],fun hh => (show False from hh).elim⟩

variable (x : L.other → Move V)

theorem account (H : ∀ a, Term h P W₀ ((R.row a).port T) (x a)) :
    R.massBound W₀ (fun a _ => x a) h (fun _ => W₀.neighbor h T) P
      (fun _ => X.noRequests) T := by
  unfold massBound volume
  rw [X.no_orders,zero_add]
  have hs : 0 ≤ ((∑ a, (x a).fee : ℚ) : ℝ) :=
    (Rat.cast_nonneg (K := ℝ)).mpr (sum_nonneg fun a _ => (H a).pos)
  have hg : 0 ≤ ((L.grant (fun _ => W₀.neighbor h T) T : ℚ) : ℝ) :=
    (Rat.cast_nonneg (K := ℝ)).mpr (sent_value h W₀)
  split
  case isFalse => exact add_nonneg hs hg
  rename_i hT
  rcases (mem_filter.mp hT).2.1 with ⟨⟨S,m,hS⟩,hm⟩|⟨a,ha⟩
  · rw [L.grant_eq _ h hS,other_price h W₀ (show m ≠ .last from (hS.how_eq h) ▸ hm)]
    exact le_add_of_nonneg_left hs
  have hx := (H a).price
  rw [ite_eq_left ha] at hx
  exact (hx.trans ((Rat.cast_le (K := ℝ)).mpr
    (single_le_sum (fun j _ => (H j).pos) (mem_univ a)))).trans (le_add_of_nonneg_right hg)

end Team
end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
