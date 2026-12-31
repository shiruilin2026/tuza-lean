import Tuza.Direct16Pair
import Tuza.Direct22Description

/-! ## §16. The row at all its actual contacts, with the full ledger -/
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
open Tuza.Requests (Offer)
variable {o o' : Offer} {q : ℚ} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}



open MultipleRow

namespace Stage16

variable (A : X.MultipleRow i) (he : A.eligible16) (μ : Moves V)

/-- All heads designations and all possible recipients, fixed before any bids. -/
def row (he : A.eligible16) (T : Edges V) : Port X i T :=
  if ht : T ∈ A.ask16 then .ask A he ht else
  if ht : T ∈ A.receive16 then .intake A he ht else .closed

def inward := A.receive16.filter fun T => (μ T).fee < 0

theorem inward_sub : inward A μ ⊆ A.receive16 := filter_subset ..

theorem ask_port (ht : T ∈ A.ask16) : row A he T = .ask A he ht := by
  rw [row,dite_eq_left ht]

theorem intake_port (h : IsOptimal (triangles G) F) (ht : T ∈ A.receive16) :
    row A he T = .intake A he ht := by
  rw [row,dite_eq_right (disjoint_right.mp (A.ask_receive16 h) ht),dite_eq_left ht]

theorem active_port (ht : T ∈ A.receive16 ∨ T ∈ A.ask16) : (row A he T).active := by
  unfold row
  split
  · trivial
  split
  · trivial
  exact False.elim (ht.elim (by assumption) (by assumption))

theorem varying {A : X.MultipleRow i} {μ : Moves V} (H : (μ T).ask A T) :
    A.Offer16 (fun T => (μ T).gate) (fun T => (μ T).fee) T := by
  cases H with
  | paid hc hh => exact .paid hc hh
  | single hp hh => exact .single hp hh
  | test hc hh => exact .test hc hh

variable (h : IsOptimal (triangles G) F)
    (hm : ∀ T, (row A he T).legal (μ T))

include hm

theorem outgoing (T : Edges V) (ht : T ∈ A.ask16) :
    A.Offer16 (fun T => (μ T).gate) (fun T => (μ T).fee) T := by
  have hh := hm T
  rw [ask_port A he ht] at hh
  exact varying hh

include h

theorem incoming (ht : T ∈ A.receive16) : (μ T).accepts (39/4) := by
  have hh := hm T
  rw [intake_port A he h ht] at hh
  exact hh

theorem unpaid (ht : T ∈ A.receive16) (hn : T ∉ inward A μ) :
    (μ T).fee = 0 ∧ ∀ w s, ¬ (μ T).gate w s := by
  exact (incoming A he μ h hm ht).resolve_left fun hh =>
    hn (mem_filter.mpr ⟨ht,hh.trans_lt (by norm_num)⟩)

theorem inward_bound (ht : T ∈ inward A μ) : (μ T).fee ≤ -(39/4) := by
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  exact (incoming A he μ h hm ht).resolve_right fun hh => hn.ne hh.1

theorem ledger : movesCost μ ≤ ((∑ T ∈ A.ask16, (μ T).fee : ℚ) : ℝ)
    - 39/4 * (inward A μ).card := by
  have hd : Disjoint A.ask16 (inward A μ) := (A.ask_receive16 h).mono_right (inward_sub A μ)
  have hz : ∑ T, (μ T).fee =
      (∑ T ∈ A.ask16, (μ T).fee) + ∑ T ∈ inward A μ, (μ T).fee := by
    rw [←sum_union hd]
    symm
    apply sum_subset (subset_univ _)
    intro T _ hn
    rw [mem_union,not_or] at hn
    by_cases ht : T ∈ A.receive16
    · exact (unpaid A he μ h hm ht hn.2).1
    have hh := hm T
    rw [row,dite_eq_right hn.1,dite_eq_right ht] at hh
    exact hh
  have hv : (∑ T ∈ inward A μ, (μ T).fee) ≤
      -(39/4) * (inward A μ).card := by
    have hs := sum_le_sum (s := inward A μ) (fun _ ht => inward_bound A he μ h hm ht)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using hs
  rw [movesCost,hz,Rat.cast_add]
  have hu := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at hu ⊢
  linarith only [hu]

variable {P : X.Plans} {b : Bool} (R₀ : A.Receipt16 K P (fun T => (μ T).gate)
    (fun T => (μ T).fee) (inward A μ))

theorem exposed (ho : R₀.omit16 w s b T) (hn : ¬X.ToRegular i T) :
    (row A he T).active ∧ ¬(μ T).gate w s := by
  obtain ⟨_,ht,hh⟩ := R₀.open16 hn ho
  refine ⟨active_port A he (hh.imp_right And.left),?_⟩
  rcases hh with hr|⟨_,hg⟩
  · exact (unpaid A he μ h hm hr ht).2 _ _
  exact hg

theorem settle (hl : i ∈ late X) (hE : i ∉ E) :
    Local (simple (row A he)) h K P W₀ E μ v₀ long R₀.omit16 R₀.net16 R₀.orders := by
  refine ⟨R₀.pay,?_,fun _ _ _ _ ho hn => R₀.regular16 hn ho,fun hf => (hE hf).elim,
    fun _ _ _ _ _ ho => ho.1,fun _ _ _ _ _ ho hn _ => exposed A he μ h hm R₀ ho hn,?_⟩
  · have hq : prepCost W₀ ((simple (row A he)).list W₀ μ) = 0 := by
      simp [prepCost,Description.list,simple]
    rw [hq,Receipt16.net16]
    linarith only [ledger A he μ h hm]
  intro a g r f _ J _ w s ho
  obtain ⟨j,hj⟩ := (X.mem _).mp J.left
  have ht : j ∈ team X := (in_team X).mpr (mem_union_right _
    (mem_union_left _ (hj.symm ▸ a.property)))
  let z : Call X {g,f,r} :=
    ⟨i,j,f,g,r,hl,ht,by rw [hj]; exact J.flip,insert_comm _ _ _⟩
  exact (exposed A he μ h hm R₀ ho (wire_no_reg16 h z rfl)).1

end Stage16

theorem available16 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans) (hl : i ∈ late X) (A : X.MultipleRow i) (he : A.eligible16) :
    Available h K P i := by
  refine ⟨simple (Stage16.row A he),?_⟩
  intro W₀ E μ v₀ long _ hp _ _ _ hm
  obtain ⟨R₀⟩ := A.offered16 h hi K P he (Stage16.inward_sub A μ)
    (Stage16.outgoing A he μ hm)
  exact ⟨_,_,_,Stage16.settle A he μ h hm R₀ hl (fun h' => hp.mp h')⟩

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

