import Tuza.Short19KEstimate
import Tuza.TripleReduction
import Tuza.PrimeGeometry

/-! # The residual cases after taking all marked or absent D' additions facing scarce or K sites -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T U W : Edges V} {e f r k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
variable (X : C.RegularIndex) {i : Fin (singleCount F)}

def residualK19 := X.pagePending \ X.dSitesK19

theorem gapK19_bounds :
    0 ≤ X.gapK19 ∧ X.gapK19 ≤ X.pageGap ∧ X.gapK19 ≤ 30 * X.residualK19.card := by
  have hh (i) (hi : i ∈ X.pagePending) : 0 ≤ X.poolPrice X.paidSitesAll i - 86 :=
    sub_nonneg.mpr (mem_filter.mp (X.page_pending_sub hi)).2.2.2.le
  refine ⟨sum_nonneg fun i hi => hh i (mem_sdiff.mp hi).1,
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ => hh i hi),?_⟩
  have hm := sum_le_sum (s := X.residualK19) (f := fun i => X.poolPrice X.paidSitesAll i - 86)
    (g := fun _ => (30:ℝ)) (fun i _ => by linarith only [X.pending_upper i])
  simpa [gapK19,residualK19,mul_comm] using hm

include h in
theorem short_residualK19 {g p : Sym2 V} (hu : i ∈ X.residualK19)
    (A : C.ThirdGrowth (X.entry i) e f g k) (hg : C.fullTriangles g = ∅)
    (hb : (C.baseTriangles f).card ≤ 1) (B : C.Primary f p k)
    (hp : SinglePartner F (X.entry i) {f,p,k}) :
    ∃ U, C.PriorityJoin (X.entry i) U f p k ∧
      (U ∉ C.scarceSites ∪ X.shortMembers ∨ ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F ∧
        C.PrimeRule (X.entry i) {f,p,k} {f,q,t} e f f) := by
  obtain ⟨U,hU,hne,hm⟩ := hp
  have hu' : p ∈ U := by
    obtain ⟨a,ha,ha'⟩ := not_disjoint_iff.mp hm
    rw [mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact False.elim (hne (singleton_injective (h.feasible.owner hU A.single
        (show a ∈ support {U} by simpa using ha') (by simpa using A.second))))
    · exact ha'
    exact False.elim (B.outer (mem_union_left _ (IsFeasible.single_sub hU ha')))
  refine ⟨U,⟨A.single,hU,A.second,hu',B.outer,B.triangle⟩,?_⟩
  by_cases hs : U ∈ C.scarceSites ∪ X.shortMembers
  case neg => exact .inl hs
  right
  have hex : ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F := by
    by_contra hn
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
      ⟨⟨e,f,g,k,p,A,B,hg,hb,hn,⟨U,hs⟩,hu'⟩⟩⟩)
  obtain ⟨q,d,t,J,ho⟩ := hex
  have hp : SinglePartner F (X.entry i) {f,p,k} := ⟨U,hU,hne,hm⟩
  exact ⟨_,_,_,J,ho,A.same_rule h B hp hg hb J ho⟩

include h hi in
theorem reduceK19 (hu : i ∈ X.residualK19) :
    C.ShortObstacle (X.entry i) ∨
    (∃ e f g r t, C.TripleOne (X.entry i) e f g r t ∧ C.BaseKey f t ∧ (C.baseTriangles e).Nonempty) ∨
    (∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∨
    (∃ e f g k p d t, C.ThirdGrowth (X.entry i) e f g k ∧ C.SideBase (X.entry i) e g p d t ∧
      t ∉ extended G F ∧ C.fullTriangles g = {{g,p,t}}) ∨
    (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅) ∨
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      (C.baseTriangles f).card ≤ 1 ∧ C.Primary f p k ∧
      (C.OrdinarySpoke p ∨ ∃ U, C.PriorityJoin (X.entry i) U f p k ∧
       (U ∉ C.scarceSites ∪ X.shortMembers ∨ ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F ∧
         C.PrimeRule (X.entry i) {f,p,k} {f,q,t} e f f)) := by
  refine (X.reduce_page h hi (mem_sdiff.mp hu).1).imp_right ?_
  intro ha
  refine ha.imp_right fun hb => hb.imp_right fun hc => hc.imp_right fun hd => hd.imp_right ?_
  rintro ⟨e,f,g,k,p,A,hg,hb,B,hp⟩
  exact ⟨_,_,_,_,_,A,hg,hb,B,hp.imp_right (X.short_residualK19 h hu A hg hb B)⟩

include h hi in
theorem zExtension19 : X.zSites19 ⊆ X.zSitesK19 := by
  intro i hi'
  obtain ⟨ha,⟨Z⟩⟩ := mem_filter.mp hi'
  have hn : i ∉ X.pagePending := fun he => (mem_filter.mp he).2 (X.fan_kept h hi Z.shape Z.fan)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun hv => hn (X.dSubK19 hv)⟩,
    ⟨⟨Z.o,Z.x,Z.y,Z.u,Z.shape,Z.fan,⟨Z.first.val,mem_union_left _ Z.first.property⟩,
       Z.left,⟨Z.second.val,mem_union_left _ Z.second.property⟩,Z.right⟩⟩⟩

end RegularIndex

end
end Tuza.ColorPlan


namespace Tuza.NormalBlocks
open Finset Components
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O B : GroupFamily (Sym2 V)} (N : NormalBlocks G O B) {C : ColorPlan G (B ∪ O)}
    (hb : C.B = B) (hm : C.marks = B.biUnion (blockSet G) \ supplement G O)
    (hi : C.DistinctInputs) (X : C.RegularIndex)
    (hr : C.release.card = (supplement G O).card)
include N hb hm hi hr


/-- A sufficient test using only integer counts of the remaining sites. -/
theorem count_criterionK19 (hs :
    120 * X.residualK19.card ≤ X.sites.card + 24 * X.moveSites.card + 6 * X.fanMembers.card +
      16 * X.zSitesK19.card + 42 * X.dSitesK19.card) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  refine N.criterionK19 hb hm hi X hr ?_
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hs'
  have hpos : 0 ≤ bonus G (B ∪ O) 21 11 :=
    le_trans (mul_nonneg (eta_pos _).le (Real.sqrt_nonneg _)) (le_max_left _ _)
  rw [X.cardDK19,X.cardZK19]
  linarith only [hs',hpos,X.gapK19_bounds.2.2,
    Nat.cast_nonneg (α := ℝ) (X.bookings19 N.optimal).card]

theorem no_residualK19 (hs : X.residualK19 = ∅) :
    20 * coveringNumber G + 16 * deficit (triangles G) ≤ 49 * packingNumber G := by
  apply N.count_criterionK19 hb hm hi X hr
  simp [hs]

end
end Tuza.NormalBlocks
