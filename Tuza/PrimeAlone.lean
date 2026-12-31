import Tuza.SelectedBound
import Tuza.PrimeClaim

/-! # Single-site bounds without a promise from the neighboring single -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


include h

theorem direct_M (A : C.PatternM (X.entry i) T U W Z e r) :
    X.MarkClaim K P D L i (185/2) := by
  let N := noneAllowed (ContactIndex V)
  apply X.no_consent K P D L (A.pay h (fun _ => N) N N N (-13/2) 0 0
    (fun _ _ h => False.elim h) (fun _ h => False.elim h) (fun _ h => False.elim h) ?_) (by norm_num)
  linarith only [units_nonneg N, units_nonneg (onHeads N)]

theorem prime_alone (A : C.PrimeRule (X.entry i) T W e f r) :
    X.MarkClaim K P D L i (397/4) := by
  obtain ⟨R,_,hR,hfee,hDue⟩ := TicketSite.light_receipt h.feasible A.single (U := {W})
    (fun _ ht => (mem_singleton.mp ht).symm ▸ A.light)
  have hf : R.fee = 27/4 := by simpa using hfee
  obtain ⟨M,N,H⟩ := A.payment
  let Z := Tuza.Requests.long (ContactIndex V) e
  let E := noneAllowed (ContactIndex V)
  let Y := cancelPair E lightGate M N r
  refine ⟨R,fun _ => X.noRequests,fun _ s b _ c => Z b s c ∪ Y b s c,?_,?_,hR.safe⟩
  · rw [Fintype.expect_const,mark_splits,hf,X.no_orders]
    have hz : Tuza.Requests.bill Z = 58 :=
      long_edge_bill _ (h.feasible.occupied_edges (IsFeasible.single_sub A.single A.long))
    have hy : Tuza.Requests.bill Y ≤ 69/2 := by
      refine (H.rates.relief E lightGate r).trans ?_
      rw [show units E = 0 from units_none,units_light]
      norm_num
    have hh := (Rat.cast_le (K := ℝ)).mpr ((bill_union Z Y).trans (add_le_add hz.le hy))
    push_cast at hh ⊢
    linarith only [hh]
  intro w b σ c s U g k I _ hu hh
  have hp := H.protects E lightGate K b σ c s
  have hy := hh.mono_right subset_union_right
  rcases A.complete I with hg|rfl|rfl
  · subst g
    have ha : e ∈ U := by obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I; simp
    exact False.elim (disjoint_left.mp hh ha (mem_union_left _ (mem_buy (I.unpaid hu).1)))
  · exact False.elim (hp.1 hu hy)
  have hb : b = true := hp.2 hu hy
  subst b
  exact .inr (.inl (hDue K σ c _ (mem_singleton_self _) hu))

include hi
theorem growing_light (hu : i ∈ X.claimPending)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (J : C.SideBase (X.entry i) e g q d t) (ho : t ∉ extended G F) :
    X.MarkClaim K P D L i (397/4) := by
  obtain ⟨K',P',L',hn⟩ := X.unaffordable hu
  rcases X.third_bill h hi K' P' X.paidSitesAll (X.selectedRule L') A J ho with B|⟨rfl,hf⟩
  · exact False.elim (hn (X.claim_mark K' P' _ _ B))
  obtain ⟨p,B⟩ := A.basic.primary
  rcases B.other h A.single A.second with H|H
  · exact X.duo_claim_mono K P D L
      (X.giant_uniform h hi K P D L (X.third_spoke_pending h hi hu A J B H hf)) (by norm_num)
  have R := A.common_rule h B H hf J
  exact X.prime_alone h K P D L R

theorem narrow_light (hu : i ∈ X.claimPending)
    (A : C.ThirdGrowth (X.entry i) e f g r)
    (hg : C.fullTriangles g = ∅) (hb : (C.baseTriangles f).card ≤ 1)
    (B : C.Primary f p r) (hp : C.OrdinarySpoke p ∨ SinglePartner F (X.entry i) {f,p,r}) :
    X.MarkClaim K P D L i (397/4) := by
  rcases hp with H|H
  · exact X.duo_claim_mono K P D L
      (X.giant_uniform h hi K P D L (X.giant_pending h hi hu A hg hb B H)) (by norm_num)
  by_cases hx : ∃ b d t, C.SideBase (X.entry i) e f b d t ∧ t ∉ extended G F
  · obtain ⟨b,d,t,J,ho⟩ := hx
    have R := A.same_rule h B H hg hb J ho
    exact X.prime_alone h K P D L R
  exact X.duo_claim_mono K P D L (X.short_direct h K P D L A hg hb B hx) (by norm_num)

end
end Tuza.ColorPlan.RegularIndex
