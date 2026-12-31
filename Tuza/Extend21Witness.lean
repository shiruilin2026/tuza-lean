import Tuza.Extend21Weight

/-! # Structure of the remaining growing singles

The lone right contact must meet a dispensable incidence at an anchored
single outside every class of the main correction. Both singles are
anchors, and a direct payment on the sender costs at most 87.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Requests (act buy mem_buy Gpayment Gsecond twoRed)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g r t k l p q : Sym2 V}
    {a x y u v w z : V} {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace TripleOne
variable (A : C.TripleOne S e f g r t)
include A h
theorem four_at21 (J : C.BaseKey f t) (hn : C.baseTriangles e = ∅) (B : C.Primary g q r) :
    C.PatternO S {g,q,r} := by
  obtain ⟨p,H⟩ := A.first.basic.primary
  obtain ⟨d,D⟩ := A.mid.basic.primary
  obtain ⟨a,b,E,ht,he⟩ := A.addition h J
  refine ⟨A.second_single h J B.basic,_,_,_,_,_,
     ⟨_,_,B.payment h H A.single A.right A.left A.fg.symm⟩,A.other_pair h D E ht,?_⟩
  intro T l k I
  have hl := I.2.2.1
  have hm := I.full
  rw [A.edges_eq h,mem_insert,mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · rw [A.long_list h J,hn,union_empty] at hm
    exact .inr (.inr (.inl (D.singleton (one_count A.single A.long A.mid) hm)))
  · rw [(A.short_lists h).1,he,mem_union,mem_singleton] at hm
    exact hm.elim (fun hh => .inr (.inl (H.singleton (one_count A.single A.left A.first) hh)))
      (fun hh => .inr (.inr (.inr hh)))
  rw [A.no_other_growth h J] at hm
  exact .inl (B.singleton (one_count A.single A.right A.second) hm)


end TripleOne

end
end Tuza.ColorPlan

namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable (X : C.RegularIndex) (E : Finset (Edges V))
include h hi

theorem four_witness21 (hu : i ∈ X.openClaims (X.withFour21 E))
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t) :
    IsAnchor G (X.entry i) ∧ C.baseTriangles e = ∅ ∧
    ∃ j p, X.entry j ∉ X.mainGroup ∧ IsAnchor G (X.entry j) ∧
      Disjoint (X.entry i) (X.entry j) ∧ C.PriorityJoin (X.entry i) (X.entry j) g p r ∧
      X.BasicOpposite i {g,p,r} j ∧ C.PatternO (X.entry i) {g,p,r} := by
  obtain ⟨hn,U,p,ho,H⟩ := X.four_outside21 h hi E hu A J
  have B : C.Primary g p r := ⟨H.contact,C.single_nonbase h.feasible H.right H.second,H.outer⟩
  have R := A.four_at21 h J hn B
  have hc := (mem_filter.mp (X.local_claim_pending_sub (mem_sdiff.mp hu).1)).2
  have he : ¬ X.Cleared ∅ i {g,p,r} := fun ht => hc (.inr (.inl ⟨_,R,ht⟩))
  unfold Cleared at he
  push Not at he
  obtain ⟨l,k,I,_,hd,_⟩ := he
  obtain ⟨j,hj⟩ := X.basic_opposite h I B.open_triad hd
  obtain ⟨a,b,D,_⟩ := hj.2.2.2
  have hp : p ∈ X.entry j := by
    have ha := D.demand_mem
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hj.2.1 (X.away h D.2.2.1 A.right))
    · exact D.2.2.1
    exact False.elim (H.outer (mem_union_left _ (IsFeasible.single_sub (X.entry_single j) D.2.2.1)))
  have hU : U = X.entry j := singleton_injective (h.feasible.owner H.right
    (X.entry_single j) (show p ∈ support {U} by simpa using H.second) (by simpa using hp))
  subst U
  refine ⟨by_contra fun hh => not_self_key h hh A.single A.left J,hn,j,p,ho,
    disp_anchored_at h hi (X.entry_single j) hj.2.2.1,?_,H,hj,R⟩
  simpa only [Function.onFun,support_singleton] using
    h.feasible.disjoint A.single (X.entry_single j)
      (fun hh => hj.2.1 (X.entry.injective (singleton_injective hh.symm)))

theorem four_cap21 (hu : i ∈ X.openClaims (X.withFour21 E))
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t)
    (P : X.Plans) (K : C.BlockKit) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V) :
    X.LocalMarkClaim P K D L i 87 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,R⟩ := X.four_witness21 h hi E hu A J
  exact X.plain_four K P D L R

theorem growing_double_anchor21 (hu : i ∈ X.openClaims (X.withFour21 E))
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t) :
    IsAnchor G (X.entry i) ∧ AcrossAnchor G (X.entry i) := by
  obtain ⟨ha,_,j,p,_,hb,hd,H,_⟩ := X.four_witness21 h hi E hu A J
  exact ⟨ha,_,hb,hd,_,H.contact,not_disjoint_iff.mpr ⟨g,H.first,by simp⟩,
    not_disjoint_iff.mpr ⟨p,H.second,by simp⟩⟩

end
end Tuza.ColorPlan.RegularIndex

namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)

include N hb hm hi


variable (all : Bool)
include hr

theorem weighted_round21
    (hc : 24 * packingWeight G ≤ 384 + 6144 * deficit (triangles G) +
      12 * jointCreditGZD19 O B X + 4 * X.jointBonus + X.extraPaid21 all +
      780 * X.heavyNarrow21.card) : Bound49 G := by
  by_contra h
  have := N.weighted_obstruction21 hb hm hi X hr all h
  omega

theorem weighted_analytic21
    (hc : 24 * (packingWeight G : ℝ) ≤ 780 * X.heavyNarrow21.card +
      12 * jointCreditGZD19 O B X + 4 * X.jointBonus + X.extraPaid21 all +
      1728/25 * bonus G (B ∪ O) 21 11) :
    20 * (coveringNumber G : ℝ) + 16 * (deficit (triangles G) : ℝ) +
      max (9 * eta 21 * Real.sqrt (packingNumber G))
        (spreadConstant 21 11 * supportRadius G (B ∪ O)) ≤ 49 * (packingNumber G : ℝ) :=
  (N.weighted_excess21 hb hm hi X hr all).absorb N.optimal (by linarith only [hc])

end
end Tuza.NormalBlocks
