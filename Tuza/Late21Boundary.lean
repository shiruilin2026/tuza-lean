import Tuza.Late21Criterion

/-! # Surviving requests use long edges at any other late sites

Identify the chosen long edge intrinsically from a singleton triple.
This removes dependence on the witnesses used to choose the labels. -/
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


include h

theorem LatePair.off_long (A : C.LatePair S e r) (hf : f ∈ S) (hne : f ≠ e) :
    C.BasicKey f r := by
  cases A with
  | fan Z =>
    rcases ClassZ.sides hf hne with rfl|rfl
    · have B := Z.primary h
      exact ⟨B.outer,_,B.partner,B.triangle⟩
    have B := Z.flip.primary h
    exact ⟨B.outer,_,B.partner,B.triangle⟩
  | grows A =>
    rcases ClassZ.sides hf hne with rfl|rfl
    · exact A.one.first.basic
    exact A.one.second.basic

theorem TripleOne.labels21 (A : C.TripleOne S e f g r t) (B : C.LatePair S k l) :
    e = k ∧ r = l := by
  have hr : l = r := by
    by_cases hf : f = k
    · exact A.second.iff.mp (B.off_long h A.right (hf ▸ A.fg.symm))
    exact A.first.iff.mp (B.off_long h A.left hf)
  refine ⟨?_,hr.symm⟩
  by_contra hn
  exact A.distinct h (hr.symm.trans (A.mid.iff.mp (B.off_long h A.long hn)))

theorem TripleOne.growing21 (A : C.TripleOne S e f g r t) (J : C.BaseKey f t) :
    C.LatePair S e r := by
  obtain ⟨a,x,y,rfl,rfl,rfl,rfl⟩ := A.coordinates h.feasible
  obtain ⟨u,rfl,_⟩ := A.paired_red h.feasible
  obtain ⟨v,rfl,H⟩ := A.long_join h.feasible J
  exact .grows ⟨A,J,H⟩

namespace RegularIndex
variable [Nonempty V] (X : C.RegularIndex) {i : Fin (singleCount F)}

theorem remaining_short21 (hu : i ∈ X.remainder21)
    (A : C.TripleOne (X.entry i) e f g r t) (J : C.BaseKey f t)
    (he : (C.baseTriangles e).Nonempty) :
    ∃ T p, T ∉ C.scarceSites ∧
      (C.PriorityJoin (X.entry i) T f p r ∨ C.PriorityJoin (X.entry i) T g p r) ∧
      (T ∈ X.lateSites21 → p = X.labels21.long T) := by
  have h21 := (X.mem_remainder21.mp hu).1
  have hn := (X.mem_residual21.mp h21).2
  obtain ⟨T,p,ht,hj⟩ := (A.destinations h J he).resolve_left hn
  have B := A.growing21 h J
  have hm : X.entry i ∈ X.lateSites21 := mem_filter.mpr ⟨mem_image_of_mem _ h21,e,r,B⟩
  have hl := (A.labels21 h (X.labels21.valid _ hm)).1
  refine ⟨T,p,ht,hj,fun hT => ?_⟩
  rcases hj with hj|hj
  · exact X.unpaired21 h hu B hj (hl ▸ A.ef.symm) hT
  exact X.unpaired21 h hu B hj (hl ▸ A.eg.symm) hT

include hi in
theorem reduce_remaining21 (hu : i ∈ X.remainder21) :
    C.ShortObstacle (X.entry i) ∨
    (∃ e f g r t, C.TripleOne (X.entry i) e f g r t ∧ C.BaseKey f t ∧ (C.baseTriangles e).Nonempty ∧
      ∃ T p, T ∉ C.scarceSites ∧ (C.PriorityJoin (X.entry i) T f p r ∨ C.PriorityJoin (X.entry i) T g p r) ∧
        (T ∈ X.lateSites21 → p = X.labels21.long T)) ∨
    (∃ e f g r t, C.ShortDuo (X.entry i) e f g r t) ∨
    (∃ e f g k p d t, C.ThirdGrowth (X.entry i) e f g k ∧ C.SideBase (X.entry i) e g p d t ∧
      t ∉ extended G F ∧ C.fullTriangles g = {{g,p,t}}) ∨
    (∃ u v x, X.entry i = tri u v x ∧ C.MultipleLengths u v x ∧ C.fullTriangles s(u,v) = ∅) ∨
    ∃ e f g k p, C.ThirdGrowth (X.entry i) e f g k ∧ C.fullTriangles g = ∅ ∧
      (C.baseTriangles f).card ≤ 1 ∧ C.Primary f p k ∧
      (C.OrdinarySpoke p ∨ ∃ U, C.PriorityJoin (X.entry i) U f p k ∧
       (U ∉ C.scarceSites ∨ ∃ q d t, C.SideBase (X.entry i) e f q d t ∧ t ∉ extended G F ∧
         C.PrimeRule (X.entry i) {f,p,k} {f,q,t} e f f)) := by
  obtain ⟨h19,_⟩ := X.mem_residual21.mp (X.mem_remainder21.mp hu).1
  refine (X.reduce19 h hi h19).imp_right fun ha => ha.imp_left ?_
  rintro ⟨e,f,g,r,t,A,J,hx⟩
  exact ⟨e,f,g,r,t,A,J,hx,X.remaining_short21 h hu A J hx⟩

end RegularIndex
end
end Tuza.ColorPlan
