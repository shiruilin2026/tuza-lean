import Tuza.Draft21Team

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)


variable (A : X.DraftFamily K (late X))

open DraftFamily
variable {m : late X} {S : Edges V} {w : JointDraw V}

/-- Leave the entire quoted price available for a request to the priority team. -/
def defer (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) : A.Permissions where
  gate := fun i T => if X.Near X.mainGroup i T then noneAllowed _ else A.gate i T
  budget := by
    intro i T ht
    split
    · rw [units_none,zero_mul]
      exact (by norm_num : (0:ℚ) ≤ 6).trans (DraftFamily.minimum _)
    exact A.gate_cost h hi ht
  coordinate := by
    intro i T ht hop
    split
    · next hn =>
      obtain ⟨j,hj,hm,hx⟩ := hn
      have ho : j ∉ late X := fun hj => (mem_sdiff.mp hj).2 ((in_team X).mpr hm)
      exact ((A.facing h hi ht ho hx).1 hop).elim
    rfl
  heads := by
    intro i T s
    split
    · exact id
    exact fun hh => by cases hh.1

def fund (i : late X) (T : Edges V) : ℚ :=
  if X.Near X.mainGroup i T then (A.row i).offer.price else 0

def pageCost (i : Fin (singleCount F)) (T : Edges V) : ℚ :=
  if ∃ w, onPage X L i T w then 9 else 0

include h hi in
theorem funding (m : late X) :
    (∑ j : (A.row m).requests, fund X K A m j) ≤
      ((defer X K A h hi).route h hi (late_outside X)).credit m := by
  rw [Permissions.credit,Permissions.unused,Permissions.costOrders,←sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hh : X.Near X.mainGroup m j
  · rw [fund,ite_eq_left hh]
    obtain ⟨_,_,I⟩ := A.incidence h hi j.property
    obtain ⟨n,hn,hm,hx⟩ := hh
    have hnr := X.no_partner_regular h I
      (X.further_outside (mem_filter.mp ((in_team X).mpr hm)).1) hn hx
    simp [Permissions.route,designationFee,hnr,defer,
      show X.Near X.mainGroup m j from ⟨n,hn,hm,hx⟩,units_none]
  rw [fund,ite_eq_right hh]
  by_cases ht : X.ToRegular m j
  · norm_num [Permissions.route,designationFee,ht,units_none]
    linarith only [DraftFamily.minimum (A.row m).offer]
  simp only [Permissions.route,designationFee,ht,↓reduceIte]
  linarith only [(defer X K A h hi).budget _ _ j.property]

include h hi in
theorem page_funded (ht : T ∈ (A.row m).requests) :
    pageCost X L m T ≤ fund X K A m T := by
  unfold pageCost
  split
  · next hh =>
    obtain ⟨w,hw⟩ := hh
    rw [fund,ite_eq_left (X.delegate_near h _ _ hw)]
    exact page_quote X h hi K L A ht hw
  unfold fund
  split
  · exact (by norm_num : (0:ℚ) ≤ 6).trans (DraftFamily.minimum _)
  exact le_rfl

include h in
theorem page_payment (i : late X) (u : (A.row i).requests) :
    ∃ (Y : JointDraw V → Coin V → C.MarkBuy) (z : JointDraw V → Coin V → C.MarkTally),
      (∀ w s, C.MarkBound (Y w s) (z w s) 4 1) ∧
      (𝔼 w, 𝔼 s, C.tallyWeight (z w s)) ≤ (pageCost X L i u : ℝ) ∧
      ∀ w s σ c, onPage X L i u w → ¬K.secured true σ c u → ¬Disjoint u.val (Y w s true σ c) := by
  obtain ⟨e,he,p,r,F,hT,_⟩ := ((A.row i).duties u u.property).side
  let G w := onHeads (selectHead (ContactIndex V) (onPage X L i u) w)
  let D (w) : SplitPurchase V := Tuza.Requests.buy (fun b s c => G w b s ∧ act e p c) e
  let Y (w) (s : Coin V) : C.MarkBuy := fun b _ => D w b s
  let z (w) (s : Coin V) : C.MarkTally := fun b σ c => ((Y w s b σ c).card : ℝ)
  refine ⟨Y,z,fun w s => MarkBound.exact_size (fun _ =>
    (buy_local ((act_local e p).map (fun v => G w true s ∧ v)) e).map Finset.card),?_,?_⟩
  · have he (w) : (𝔼 s, C.tallyWeight (z w s)) = (Tuza.Requests.bill (D w) : ℝ) := by
      simp only [z,C.tally_exact,← mark_splits (C := C) (D w)]
      simp [Y,Fintype.expect_eq_sum_div_card]
    have hb (w) : Tuza.Requests.bill (D w) = units (G w) * (1/4) := by
      unfold D
      rw [bill_buy,gate_bill,Tuza.Requests.activation F.triangle]
    have hp : (𝔼 w, Tuza.Requests.bill (D w)) ≤ pageCost X L i u := by
      simp only [hb,←expect_mul,G,selection_units]
      unfold pageCost
      split
      · linarith only [page_half X h L i u]
      next hh =>
        push Not at hh
        simp [bit,hh]
    simp only [he]
    simpa [Fintype.expect_eq_sum_div_card] using (Rat.cast_le (K := ℝ)).mpr hp
  intro w s σ c hs hn
  rw [hT] at hn ⊢
  have ha := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible (X.entry_single i) he)
    (C.nonbase_blue F.partner)
  exact not_disjoint_iff.mpr ⟨e,by simp,mem_buy ⟨⟨rfl,hs⟩,ha⟩⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
