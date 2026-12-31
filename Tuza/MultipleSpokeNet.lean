import Tuza.MultipleLowNet

/-! # Conditional heads prices with a spoke opposite (§16) -/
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
variable (M : Contract C)

include h hinj in
theorem spoke_net {Y Z : Event V} (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (hl : C.basicTriangles s(v,x) = {T,R}) (H : C.PaymentPair T R s(v,x) Y Z)
    (hm : X.NoIncoming M i) {t : ℚ}
    (hp : tailPrice C s(v,x) s(u,x) + 18 + (C.exteriorBases s(u,x)).card * (5:ℚ) +
      (X.pairDue D L M i T R + t) ≤ 86) :
    X.NetClaim K P D L M i (86 - (t : ℝ)) := by
  have H₁ := X.pair_due h hinj K P D L M (he.symm ▸ (A.arms h).1 : s(v,x) ∈ X.entry i)
    (by rw [hl]; simp) (by rw [hl]; simp) (by rw [he]; exact A.paid_long h) H
  have H₂ := A.probe_plan h hinj hg B hb K hp
  rw [←he,hl] at H₂
  obtain ⟨R',Z',hr,_,hq,hZ⟩ := H₂
  refine X.contract_net K P D L M (X.contract_charge K P D L M R' hr Z' H₁ ?_ ?_ ?_)
  · exact fun w s b c T hT => (hm w s b c T hT).elim
  · intro b σ c T e k I hd hu ha
    rcases hZ b σ c T e k I hd hu ha with hh|⟨hb,ht⟩
    · exact .inl hh
    by_cases hs : X.SponsoredHead D M T
    · exact .inr (.inr ⟨hb,hs⟩)
    exact .inr (.inl ⟨hb,ht,hs⟩)
  have hq' := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hq'
  linarith only [hq']

include h hinj in
theorem spoke_received (he : X.entry i = tri u v x) (A : C.MultipleLengths u v x)
    (hg : C.fullTriangles s(u,v) = ∅) (B : C.Primary s(u,x) p r) (hb : C.OrdinarySpoke p)
    (hy : (C.exteriorBases s(u,x)).card ≤ 2)
    (hc : 3 ≤ (C.baseTriangles s(u,x)).card)
    (hm : X.HighOrders M i s(v,x)) :
    X.ContractClaim K P D L M i (86 + 39/4) := by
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
  refine X.contract_home K P D L M he R hr (fun c => Y c ∪ Z c)
    (A.many_home h hinj hg K hc) (X.empty_bill K P D L i) ?_ ?_ ?_
  · intro w s b c T hT σ hu
    obtain ⟨rfl,ht⟩ := hm w s b c T hT
    exact ⟨rfl,fun ha => hY K σ c T ht hu (ha.mono_right subset_union_left)⟩
  · intro σ c T e k I _ hn hdis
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
  have hy' : ((C.exteriorBases s(u,x)).card : ℚ) ≤ 2 := by exact_mod_cast hy
  have hp : 72 * (𝔼 c, ((Y c ∪ Z c).card : ℚ)) + 319/8 + R.fee ≤ 86 + 39/4 := by
    rw [hfee]
    linarith only [hh,hq,hz,hy']
  rw [add_zero]
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  push_cast at hp' ⊢
  exact hp'

end RegularIndex
end
end Tuza.ColorPlan
