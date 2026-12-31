import Tuza.Direct16Mate

/-! ## §16. Conditional spoke purchase, including the saving when both
basic contacts are active but neither exterior addition is active -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


open Credits (bit)
variable {I : Finset (Edges V)}

def spokeBuy16 (p r : Sym2 V) (c : V → Bool) : Edges V :=
  if act A.short p c then (if A.extra16 c then {A.short} else {r}) else ∅

def partnerBuy16 (p q : Sym2 V) (c : V → Bool) : Edges V :=
  if act A.long q c ∧ ¬(act A.short p c ∧ ¬A.extra16 c) then {A.long} else ∅

theorem spoke_bill16 (D : C.Primary A.short p r) :
    billed16 (A.spokeBuy16 p r) = 18 := by
  have hh (c) : ((A.spokeBuy16 p r c).card : ℚ) = bit (act A.short p c) := by
    unfold spokeBuy16
    split_ifs <;> simp_all
  unfold billed16
  simp_rw [hh]
  change 72 * mass (act A.short p) = _
  rw [Tuza.Requests.activation D.triangle]
  norm_num

include h in
theorem partner_bill16 (hy : A.y16 = 2) (D : C.Primary A.short p r) (B : C.Primary A.long q r) :
    billed16 (A.partnerBuy16 p q) = 18 - 72/32 := by
  have hh (c) : ((A.partnerBuy16 p q c).card : ℚ) =
      bit (act A.long q c) - bit (act A.short p c ∧ act A.long q c ∧ ¬A.extra16 c) := by
    by_cases ha : act A.short p c <;> by_cases hb : act A.long q c <;>
      by_cases he : A.extra16 c <;> simp [partnerBuy16,ha,hb,he]
  unfold billed16
  simp_rw [hh]
  rw [expect_sub_distrib]
  change 72 * (mass (act A.long q) - mass (fun c =>
    act A.short p c ∧ act A.long q c ∧ ¬A.extra16 c)) = _
  rw [Tuza.Requests.activation B.triangle,A.save16 h hy D B]
  norm_num

include h in
theorem spoke_ticket16 (hy : A.y16 ≤ 2) (D : C.Primary A.short p r) (hd : C.OrdinarySpoke p) :
    ∃ R : C.TicketSite (X.entry i), R.DuoRoles ∧ R.fee = A.y16 * (5:ℚ) ∧
      Cut.Reads 8 (A.spokeBuy16 p r) ∧
      (∀ c, ∀ e ∈ A.spokeBuy16 p r c, e ∈ X.entry i ∨ e ∉ extended G F) ∧
      ∀ σ c T k, C.Incidence (X.entry i) T A.short k →
        ¬K.secured true σ c T → Disjoint T (A.spokeBuy16 p r c) → R.Due T true c := by
  have hu : ∀ T ∈ C.exteriorBases A.short, C.ConditionalUser (X.entry i) T A.short p := by
    rw [A.atSite]
    exact A.sizes.spoke_users h D hd
  obtain ⟨R,hr,hq,hc⟩ := conditional_site h.feasible (X.entry_single i) hu
  refine ⟨R,hr,hq,?_,?_,?_⟩
  · exact (act_local A.short p).by_two (A.extra_local16 h hy) _
      (fun _ _ ha hb => by simp [spokeBuy16,ha,hb])
  · intro c e he
    unfold spokeBuy16 at he
    split_ifs at he
    · exact .inl ((mem_singleton.mp he).symm ▸ (A.arms h).2.1)
    · exact .inr ((mem_singleton.mp he).symm ▸ D.outer)
    exact (notMem_empty _ he).elim
  intro σ c T k J hn hz
  obtain ⟨hk,_,ht⟩ := J.at_outer h.feasible hn
  rcases hk with hk|hk
  · obtain rfl := D.singleton A.sizes.short (J.basic hk)
    have ha : act A.short p c := BlockKit.unpaid_act hn J.2.2.2.1 D.trial.blue
    exfalso
    by_cases he : A.extra16 c
    · exact disjoint_left.mp hz J.demand_mem (by simp [spokeBuy16,ha,he])
    exact disjoint_left.mp hz (by simp : r ∈ ({A.short,p,r} : Edges V)) (by simp [spokeBuy16,ha,he])
  apply hc K σ c _ (J.option hk) hn
  intro ha
  have he : A.extra16 c := ⟨k,mem_exteriorOptions.mpr hk,ht⟩
  exact disjoint_left.mp hz J.demand_mem (by simp [spokeBuy16,ha,he])

include h in
theorem partner_ticket16 (hy : A.y16 = 2) (p : Sym2 V)
    (B : C.Primary A.long q r) :
    Cut.Reads 12 (A.partnerBuy16 p q) ∧
    (∀ c, ∀ e ∈ A.partnerBuy16 p q c, e ∈ X.entry i) ∧
    ∀ σ c, ¬K.secured true σ c {A.long,q,r} →
      ¬Disjoint {A.long,q,r} (A.spokeBuy16 p r c ∪ A.partnerBuy16 p q c) := by
  refine ⟨?_,?_,?_⟩
  · refine ((act_local A.long q).pair (act_local A.short p) Prod.mk).by_two
      (A.extra_local16 h hy.le) _ ?_
    intro c d ha hb
    obtain ⟨he,hf⟩ := Prod.mk.inj ha
    simp [partnerBuy16,he,hf,hb]
  · intro c e he
    unfold partnerBuy16 at he
    split at he
    · exact (mem_singleton.mp he).symm ▸ (A.arms h).1
    exact (notMem_empty _ he).elim
  intro σ c hn hd
  have hb : act A.long q c := BlockKit.unpaid_act hn
    (C.single_edge_blue h.feasible (X.entry_single i) (A.arms h).1) B.trial.blue
  by_cases he : act A.short p c ∧ ¬A.extra16 c
  · exact disjoint_left.mp hd (by simp : r ∈ ({A.long,q,r} : Edges V))
      (mem_union_left _ (by simp [spokeBuy16,he.1,he.2]))
  exact disjoint_left.mp hd (by simp : A.long ∈ ({A.long,q,r} : Edges V))
    (mem_union_right _ (by rw [partnerBuy16,ite_eq_left ⟨hb,he⟩]; simp))

theorem spoke_price16 (hl : A.Low) (hs : ¬A.single16) (hx : A.x16 = 0)
    (hm : A.mates16 = {T}) (ht : T ∈ C.basicTriangles A.long) :
    A.reserve16 = if A.y16 = 0 then 12 else if A.y16 = 1 then 21 else 9 := by
  have hj : ¬A.joint16 := fun hj => by have := hj.1; omega
  have hy : A.y16 ≤ 2 := Nat.le_of_lt_succ (not_le.mp hl.1)
  have hc : (C.basicTriangles A.long \ A.mates16).card = 1 := by
    rw [hm,← erase_eq,card_erase_of_mem ht,(show (C.basicTriangles A.long).card = 2 from A.sizes.two)]
  have hh (R) (hr : R ∈ C.basicTriangles A.long \ A.mates16) :
      A.limit16 R = if A.y16 = 2 then 9 else 12 := by
    simp [limit16,hs,(mem_sdiff.mp hr).2]
  have hf : ∑ R ∈ C.basicTriangles A.long \ A.mates16, A.limit16 R =
      if A.y16 = 2 then 9 else 12 := by
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,hc]
    simp
  rw [reserve16,ite_eq_right hj]
  by_cases h₁ : A.y16 = 1
  · have hA : A.ask16 = C.basicTriangles A.long := by simp [ask16,hl.2,hs,h₁]
    have hsub : A.mates16 ⊆ C.basicTriangles A.long := hm.symm ▸ singleton_subset_iff.mpr ht
    rw [hA,← sum_sdiff hsub,hf,hm,sum_singleton]
    norm_num [h₁,limit16,hs,hm]
  have hA : A.ask16 = C.basicTriangles A.long \ A.mates16 := by simp [ask16,hl.1,hl.2,hs,h₁]
  rw [hA,hf]
  split_ifs <;> first | rfl | omega


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
