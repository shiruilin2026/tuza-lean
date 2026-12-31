import Tuza.SupplyPrime
import Tuza.MultipleReserveMatched

/-! # A low shared price for the short basic contact with a single partner -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hinj hg


theorem reserve_assisted (hs : C.OnlySingles (tri u v x) s(u,x)) :
    X.Assisted K P D L (releasedEdges C) i 67 := by
  obtain ⟨Z,_,hz,hZ⟩ := duo_purchase h.feasible A.single (A.arms h).1 (C.basic_sub_full _)
  rw [A.two,show 72 * rate 2 = 27 by decide +kernel] at hz
  have hf := h.feasible.occupied_edges (IsFeasible.single_sub A.single (A.arms h).1)
  have hh : (𝔼 c, ((longCross s(v,x) c).card : ℚ)) = 1/2 := by
    rw [← Cut.edge_half hf false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c s(v,x) <;> simp [longCross,crossing,hh]
  let U : SplitPurchase V := fun b _ c => if b then Z c else longCross s(v,x) c
  have hm : Tuza.Requests.bill U ≤ 49 := by
    simp only [Tuza.Requests.bill,Tuza.Requests.price,Fintype.expect_const,U]
    rw [branches (fun b => 𝔼 c, (((if b then Z c else longCross s(v,x) c)).card : ℚ))]
    simp only [Bool.false_eq_true,↓reduceIte,hh]
    linarith only [hz]
  obtain ⟨W,hw⟩ := card_eq_one.mp A.short
  have hW : W ∈ C.basicTriangles s(u,x) := by rw [hw]; simp
  obtain ⟨ht,p,hp,r,hr,rfl⟩ := C.mem_basicTriangles.mp (id hW)
  let W : Edges V := {s(u,x),p,r}
  obtain ⟨Q,hQ,hW'⟩ := X.designation_order h hinj P i W true
  let Y : SplitPurchase V := Tuza.Requests.buy
    (fun b s c => denied (X.outerGate D i W) b s ∧ act s(u,x) p c) s(u,x)
  let R := TicketSite.nil C (X.entry_single i)
  refine ⟨R,fun _ => Q,fun _ s b _ c => U b s c ∪ Y b s c,?_,?_,
    fun a => False.elim (notMem_empty _ a.property)⟩
  · refine (add_le_add le_rfl ((Rat.cast_le (K := ℝ)).mpr R.net_le)).trans ?_
    simp only [R,ClaimCost,Fintype.expect_const,mark_splits,TicketSite.nil_fee,Rat.cast_zero,add_zero]
    have hh : Tuza.Requests.bill Y + X.designationFee i W true ≤ 18 := by
      unfold Y
      rw [bill_buy,gate_bill,units_denied,Tuza.Requests.activation ht]
      have hf' : 0 ≤ X.designationFee i W true := by unfold designationFee; split <;> norm_num
      linarith only [X.outer_gain D i W,hf']
    have hu : Tuza.Requests.bill (fun b s c => U b s c ∪ Y b s c) +
        X.designationFee i W true ≤ 67 := by linarith only [hh,hm,bill_union U Y]
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hu'
    linarith only [hu',hQ]
  intro w b σ c s T e k I _ hu ha
  have hh := I
  rw [he] at hh
  rcases where_paid hg hh with rfl|rfl
  · rcases A.short_list I.full with hB|hB
    · rw [hw,mem_singleton] at hB
      subst T
      have hq : X.outerGate D i W b s := by
        by_contra hh
        have ht' := BlockKit.unpaid_act hu (C.single_edge_blue h.feasible A.single (A.arms h).2.1)
          (C.nonbase_blue hp)
        exact disjoint_left.mp ha (by simp : s(u,x) ∈ _)
          (mem_union_right _ (mem_buy ⟨hh,ht'⟩))
      have hP : SinglePartner F (X.entry i) W := by rw [he]; exact hs _ hW
      rcases X.outer_obligation h D L (Q := Q) (w := w) (s := s) I hP
          (.inl ⟨⟨hW' b (.inl rfl),hq⟩,open_basic hW⟩) with ⟨rfl,j,J⟩|H
      · exact (X.assist_opposite (E := releasedEdges C) rfl J).imp_right Or.inl
      exact .inr (.inr (.inr H))
    exact .inl (.inl (released_hit hB))
  cases b with
  | false =>
    exact False.elim (disjoint_left.mp ha I.demand_mem (mem_union_left _ (by
      have hc : crossing s(v,x) c := (I.unpaid hu).1
      simp [U,longCross,hc])))
  | true =>
    rcases (I.at_outer h.feasible hu).1 with hk|hk
    · exact False.elim (hZ K σ c T (I.basic hk) hu (ha.mono_right subset_union_left))
    exact .inl (.inl (released_hit (mem_exteriorBases.mp (I.option hk)).1))

theorem reserve_one_spoke (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (hy : (C.exteriorBases s(u,x)).card ≤ 1) :
    X.MarkPageBill K P D L i (365/4) := by
  have hs := A.spoke_users h B hb
  rw [←he] at hs
  obtain ⟨R,hr,hfee,hd⟩ := conditional_site h.feasible (X.entry_single i) hs
  let Z : (V → Bool) → Edges V := fun c => if act s(u,x) p c then {s(u,x)} else ∅
  have hz : 72 * (𝔼 c, ((Z c).card : ℚ)) = 18 := by
    have hh (c) : ((Z c).card : ℚ) = bit (act s(u,x) p c) := by
      by_cases hx : act s(u,x) p c <;> simp [Z,hx]
    simp_rw [hh]
    change 72 * mass (act s(u,x) p) = _
    rw [Tuza.Requests.activation B.triangle]; norm_num
  obtain ⟨Y,_,hq,hY⟩ := duo_purchase h.feasible A.single (A.arms h).1 (C.basic_sub_full _)
  rw [A.two,show 72 * rate 2 = 27 by decide +kernel] at hq
  obtain ⟨M,hM,hm⟩ := A.home h hinj hg K
  refine X.finish_bill K P D L R hr.safe (fun b σ c => if b then Y c ∪ Z c else M c σ)
    (X.empty_bill K P D L i) ?_ ?_
  · rintro (_|_) σ c T e k I hD hn hdis
    · rw [he] at I hD
      exact False.elim (hM c σ T e k I hD hn hdis)
    rw [he] at I
    change Disjoint T (Y c ∪ Z c) at hdis
    have hx := (I.at_outer h.feasible hn).1
    rcases where_paid hg I with rfl|rfl
    · have hi : ¬act s(u,x) p c := fun H => disjoint_left.mp hdis I.demand_mem
        (mem_union_right _ (by simp [Z,H]))
      rcases hx with hx|hx
      · obtain rfl := B.singleton A.short (I.basic hx)
        exact False.elim (hi (BlockKit.unpaid_act hn I.2.2.2.1 B.trial.blue))
      exact .inl (hd K σ c T (I.option hx) hn hi)
    have ht := I.basic (hx.resolve_right fun H =>
      notMem_empty _ ((A.spoke_no_outer h hinj B hb) ▸ mem_exteriorOptions.mpr H))
    exact (hY K σ c T ht hn (hdis.mono_right subset_union_left)).elim
  have hh : (𝔼 c, ((Y c ∪ Z c).card : ℚ)) ≤
      (𝔼 c, ((Y c).card : ℚ)) + (𝔼 c, ((Z c).card : ℚ)) := by
    rw [←expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  have hy' : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 1 := by exact_mod_cast hy
  simp only [markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const,add_zero]
  have hh' : 72 * (𝔼 c, ((Y c ∪ Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((M c σ).card : ℚ))
      + R.fee ≤ 365/4 := by
    rw [hfee]
    linarith only [hh,hq,hz,hy',hm,tail_cap C s(v,x) s(u,x)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh'

end RegularIndex
end
end Tuza.ColorPlan
