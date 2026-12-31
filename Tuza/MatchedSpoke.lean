import Tuza.UnsharedFineTotal
import Tuza.MultipleReserveFineCases

/-! # Reduced ticket charges for a multiple demand with a matched spoke -/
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


/-- With only light and heads tickets, charging five per contact forces
the full heads discount. -/
theorem TicketSite.fine_conditional_count (R : C.TicketSite S)
    (hr : R.DuoRoles) (hf : R.fee = R.contacts.card * 5) :
    R.fineFee ≤ (33/8) * R.contacts.card := by
  have hc : (R.contacts.card : ℚ) * 6 ≤ R.headCount + R.fee := by
    unfold headCount fee
    rw [← sum_add_distrib]
    have hh : (R.contacts.card : ℚ) * 6 = ∑ _j : R.contacts, (6 : ℚ) := by simp
    rw [hh]
    refine sum_le_sum fun j _ => ?_
    rcases (hr j).1 with h|h <;> norm_num [h,TicketRole.rate]
  have hp : (0 : ℚ) ≤ R.contacts.card := by positivity
  unfold fineFee
  linarith only [hc,hf,R.net_le,hp]

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)} {E : Finset (Edges V)}

open MultipleLengths
variable (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅)

include he A h hinj hg


theorem reserve_spoke_fine (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (hy : (C.exteriorBases s(u,x)).card ≤ 2) :
    X.FineSweep K P D L (fun _ _ _ _ _ _ => False) i (189/2) := by
  have hs := A.spoke_users h B hb
  rw [←he] at hs
  obtain ⟨R,hR,hr,hfee,hd⟩ := TicketSite.conditional_receipt h.feasible (X.entry_single i)
    (act s(u,x) p) (U := C.exteriorBases s(u,x)) hs
  have hdiscount := R.fine_conditional_count hr (by rwa [hR])
  rw [hR] at hdiscount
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
  refine ⟨R,fun _ _ => X.noRequests,fun _ _ _ b σ c => if b then Y c ∪ Z c else M c σ,
    ?_,?_,hr.safe⟩
  case refine_2 =>
    intro v' w'
    refine ⟨fun _ _ _ _ _ h => h.elim,?_⟩
    rintro (_|_) σ c _ T e k I hD hn hdis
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
      exact .inr (.inr (.inl (hd K σ c T (I.option hx) hn hi)))
    have ht := I.basic (hx.resolve_right fun H =>
      notMem_empty _ ((A.spoke_no_outer h hinj B hb) ▸ mem_exteriorOptions.mpr H))
    exact (hY K σ c T ht hn (hdis.mono_right subset_union_left)).elim
  have hh : (𝔼 c, ((Y c ∪ Z c).card : ℚ)) ≤
      (𝔼 c, ((Y c).card : ℚ)) + (𝔼 c, ((Z c).card : ℚ)) := by
    rw [←expect_add_distrib]
    exact expect_le_expect fun c _ => by exact_mod_cast card_union_le _ _
  have hy' : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by exact_mod_cast hy
  simp only [ClaimCost,X.no_orders,zero_add,markBill,Bool.false_eq_true,↓reduceIte,Fintype.expect_const]
  have hh' : 72 * (𝔼 c, ((Y c ∪ Z c).card : ℚ)) + 44 * (𝔼 c, 𝔼 σ, ((M c σ).card : ℚ))
      + R.fineFee ≤ 189/2 := by
    linarith only [hh,hq,hz,hy',hm,hdiscount,tail_cap C s(v,x) s(u,x)]
  simpa using (Rat.cast_le (K := ℝ)).mpr hh'

end RegularIndex
end
end Tuza.ColorPlan
