import Tuza.Direct22OneEnd
import Tuza.Direct20TeamAt
import Tuza.Direct16Sends

/-! ## §22. From the contact choices to a single register

The priority list is fixed by the cases before making any purchases.
First settle the contacts apart from this list. Then set the K
prepayments. All new charges at priority sites are nonnegative, so the
incoming lists used for K cannot change in this last step. -/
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
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

variable {h : IsOptimal (triangles G) F} {P : X.Plans} {R : Registry L}
    {O : L.other → Omission V} {q : L.other → ℝ} {M : L.other → X.Orders}
    {W₀ : Wire X} {μ : L.other → Moves V} {v₀ : JointDraw V → Supply F}
    {N : Edges V → Tuza.Requests.Neighbor} {Q : Edges V → X.Orders}
    {long : Fin (singleCount F) → Edges V → Prop}


def Designed (R : Registry L) (h : IsOptimal (triangles G) F) (P : X.Plans)
    (W₀ : Wire X) (v₀ : JointDraw V → Supply F)
    (long : Fin (singleCount F) → Edges V → Prop) (μ : L.other → Moves V)
    (N : Edges V → Tuza.Requests.Neighbor) (Q : Edges V → X.Orders) :=
  ∀ T, R.AtContact h P W₀ v₀ long T (fun a => μ a T) (N T) (Q T)

theorem design [Nonempty V] (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (R : Registry L) (P : X.Plans) (hs : L.ForEarly v₀) (hv : validLong X long) :
    ∃ (W₀ : Wire X), ∃ μ N Q, W₀.U = R.calls ∧ W₀.pre = R.pre W₀ μ ∧
      R.Designed h P W₀ v₀ long μ N Q := by
  obtain ⟨W₁,hu,_⟩ := Wire.choose (X := X) h hi R.calls ∅
  have first (T : Edges V) :
      ∃ x N Q, ∀ W₀ : Wire X, ¬ Nonempty (Call X T) →
        R.AtContact h P W₀ v₀ long T x N Q := by
    by_cases hc : Nonempty (Call X T)
    · exact ⟨fun _ => blank,.ordinary,X.noRequests,fun _ hn => (hn hc).elim⟩
    have hh : ∃ x N Q, ∀ W₀ : Wire X, R.AtContact h P W₀ v₀ long T x N Q := by
      by_cases ho : Outside.OneEnd X T
      · exact Outside.one_at R P hc ho hs hv h hi
      unfold Outside.OneEnd at ho
      push Not at ho
      obtain ⟨z,hz,hj⟩ := ho
      exact R.both_at h hi P v₀ long z hz hj
    obtain ⟨x,N,Q,hw⟩ := hh
    exact ⟨x,N,Q,fun W₀ _ => hw W₀⟩
  choose y n q₁ hy using first
  let μ₁ : L.other → Moves V := fun a T => if Nonempty (Call X T) then blank else y T a
  let W₀ := {W₁ with pre := R.pre W₁ μ₁}
  have final (T : Edges V) :
      ∃ x N Q, R.AtContact h P W₀ v₀ long T x N Q ∧
        ∀ a, min (μ₁ a T).fee 0 = min (x a).fee 0 := by
    by_cases hc : Nonempty (Call X T)
    · obtain ⟨x,N,Q,H⟩ := R.team_at h hi P W₀ v₀ long hu (Classical.choice hc)
      exact ⟨x,N,Q,H,fun a => by simp [μ₁,hc,blank,min_eq_right ((H.team hc).2 a)]⟩
    exact ⟨_,_,_,hy T W₀ hc,fun _ => by simp [μ₁,hc]⟩
  choose x N Q H he using final
  refine ⟨W₀,fun a T => x T a,N,Q,hu,?_,H⟩
  unfold pre
  refine biUnion_congr rfl fun a _ => ?_
  have ha : (fun T => min (μ₁ a T).fee 0) = (fun T => min (x T a).fee 0) :=
    funext fun T => he T a
  change (R.row a).list W₁ (μ₁ a) = _
  unfold Description.list
  rw [ha]

end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
