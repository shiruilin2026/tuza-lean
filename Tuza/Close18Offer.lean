import Tuza.Close18C4

/-! # A §20 batch whose exceptional C4 entries can be removed exactly -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace ScarceTable
variable (Y : C.ScarceTable) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {O : Finset (Edges V)} (L : C.KLabels O) (M : ShortGrouping O L.red L.spoke)
    (pre : Finset (Edges V)) (X : C.RegularIndex) (P : X.Plans)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)
    (hd : ∀ T ∈ O, ∀ z, T ≠ X.single z) (hY : Y.normalized)

def Shared.clear {Y : C.ScarceTable} {h : IsOptimal (triangles G) F}
    {O : Finset (Edges V)} {L : C.KLabels O} {M : ShortGrouping O L.red L.spoke}
    {pre : Finset (Edges V)} {X : C.RegularIndex} {P : X.Plans}
    {Q : C.scarceSites → Finset (Sym2 V)} {K : C.BlockKit}
    (D : Y.Shared h L M pre X P Q K) :=
  ∀ i, Y.rate i = .C4 → (Q i).card = 1 → D.price i = 98 ∧ (D.rule i).lights = ∅

include h hi hd hY
theorem offer_clear (i : C.scarceSites) (hQ : Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ (q : ℚ) (W : K.WeakRule i.val (Y.first i) (Y.obligation L M pre X P Q i) q),
      W.basicTail ∧ (q : ℝ) ≤ 86 + Y.funding h L M pre X P Q i ∧
      (Y.rate i = .C4 → (Q i).card = 1 → q = 98 ∧ W.lights = ∅) := by
  by_cases hr : Y.rate i = .C4 ∧ (Q i).card = 1
  · obtain ⟨W,hw,he⟩ := Y.sole_rule h hi L M pre X P Q K i hr.1 hr.2 hQ
    exact ⟨98,W,hw,by norm_num [funding,hr.1,hr.2,ScarceRate.sends,ScarceRate.incoming],
      fun _ _ => ⟨rfl,he⟩⟩
  obtain ⟨q,W,hw,hq⟩ := Y.strong_offer h hi L M pre X P Q K hd hY i hQ
  exact ⟨q,W,hw,hq,fun h₁ h₂ => (hr ⟨h₁,h₂⟩).elim⟩

theorem external_clear (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ D : Y.Shared h L M pre X P Q K, D.BasicTail ∧ D.clear := by
  choose q W ht hq he using fun i => Y.offer_clear h hi L M pre X P Q K hd hY i (hQ i)
  refine ⟨⟨q,W,?_⟩,ht,he⟩
  have hc := sum_le_sum (s := univ) fun i _ => Y.charges h hi L M pre X P Q i
  rw [sum_add_distrib,sum_add_distrib] at hc
  have ho := X.combineOrders_price P (Y.notices X Q · h.feasible)
  have hf : (∑ i, (q i : ℝ)) ≤
      86 * C.scarceSites.card + ∑ i, Y.funding h L M pre X P Q i := by
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      mul_comm _ (86 : ℝ)] using sum_le_sum (s := univ) fun i _ => hq i
  unfold orders revenue
  linarith only [hc,ho,hf,Y.cost_K L M pre Q]

end ScarceTable

end
end Tuza.ColorPlan

