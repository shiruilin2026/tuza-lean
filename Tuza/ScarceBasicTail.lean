import Tuza.ScarceComplete

/-! # A mixed deployment which serves every basic request on tails -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace ScarceTable
variable (Y : C.ScarceTable) {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (pre : Finset (Finset (Sym2 V)))
    (I : C.RegularIndex) (P : I.Plans)
    (Q : C.scarceSites → Finset (Sym2 V)) (K : C.BlockKit)


    (hd : ∀ T ∈ D, ∀ z, T ≠ I.single z)
    (hY : Y.normalized)

namespace Shared
variable {h Y L M pre I P Q K} (B : Y.Shared h L M pre I P Q K)

def BasicTail := ∀ i, (B.rule i).basicTail

include h in
theorem BasicTail.hit {B : Y.Shared h L M pre I P Q K} (H : B.BasicTail)
    {J : Type*} [Fintype J] (A : C.TicketSheet (J ⊕ B.batch.lights)) (U : A.Reserve)
    (X : Order V → C.MarkBuy) (π : Order V) (σ : C.B → Fin 3) (c : V → Bool)
    (i : C.scarceSites) (H' : C.Incidence i.val T e k) (hb : C.BasicKey e k)
    (hn : ¬K.secured false σ c T) :
    ¬Disjoint T (B.batch.shared h A U X π false σ c) := by
  have hh := H i c σ T e k H' hb hn
  intro hdis
  exact hh (hdis.mono_right (Subset.trans
    (subset_biUnion_of_mem (fun j => (B.rule j).tails c σ) (mem_univ i)) subset_union_right))

end Shared

include h hi hd hY

theorem strong_offer (i : C.scarceSites) (hQ : Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ (q : ℚ) (R : K.WeakRule i.val (Y.first i) (Y.obligation L M pre I P Q i) q),
      R.basicTail ∧ (q : ℝ) ≤ 86 + Y.funding h L M pre I P Q i := by
  by_cases hn : C.Drops i.val (Y.first i)
  case neg =>
    obtain ⟨q,H,hq⟩ := L.offer h hi M pre I P hd (Y.face i) (Y.row i) K hQ
    obtain ⟨W⟩ := H.rule
    exact ⟨q,W,(Y.face i).basicTail hn W,by unfold funding; linarith only [hq]⟩
  have hr := hY i hn
  have he : Y.obligation L M pre I P Q i = C.homeDuty i.val (Q i) := by
    rw [obligation,hr,ScarceRate.demand]
  rw [he]
  obtain ⟨T,k,I',_,hh⟩ := id hn
  obtain ⟨a,b,Z,_⟩ := (Y.face i).certificate h hi I' hh
  obtain ⟨R,hR⟩ := Z.complete h hi K hQ hn
  refine ⟨_,R,hR,?_⟩
  norm_num [funding,hr,ScarceRate.incoming,ScarceRate.sends]

theorem external_tail (hQ : ∀ i, Q i ⊆ C.basicKeys (Y.first i)) :
    ∃ B : Y.Shared h L M pre I P Q K, B.BasicTail := by
  choose q W ht hq using fun i => Y.strong_offer h hi L M pre I P Q K hd hY i (hQ i)
  refine ⟨⟨q,W,?_⟩,ht⟩
  have hc := sum_le_sum (s := univ) fun i _ => Y.charges h hi L M pre I P Q i
  rw [sum_add_distrib,sum_add_distrib] at hc
  have ho := I.combineOrders_price P (Y.notices I Q · h.feasible)
  have hf : (∑ i, (q i : ℝ)) ≤
      86 * C.scarceSites.card + ∑ i, Y.funding h L M pre I P Q i := by
    simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
      mul_comm _ (86 : ℝ)] using sum_le_sum (s := univ) fun i _ => hq i
  unfold orders revenue
  linarith only [hc,ho,hf,Y.cost_K L M pre Q]

end ScarceTable


end
end Tuza.ColorPlan

