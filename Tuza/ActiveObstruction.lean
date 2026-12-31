import Tuza.ActiveEstimate

/-! # Remaining obstacles for P, O and M after restricting to selected contacts
For a long M designation the only group obstruction is a non-obligation
on the long demand of a K member. For the other designations one must
protect a specific dispensable incidence on tails outside the group. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)

def TailNeed (i : Fin (singleCount F)) (T : Edges V) : Prop :=
  ∃ j ∈ X.outsideSites, j ≠ i ∧ X.entry j ∉ X.pooled ∧
    ∃ e f k, C.Incidence (X.entry i) T e k ∧ ¬C.Dispensable (X.entry i) T ∧
      C.Incidence (X.entry j) T f k ∧ C.Dispensable (X.entry j) T

def PageNeed (i : Fin (singleCount F)) (T : Edges V) (e : Sym2 V) : Prop :=
  ∃ S ∈ X.chosenK, ∃ f r, T = {e,f,r} ∧ C.MPermission (X.entry i) S e f r ∧
    ∃ g m p t j, C.KMember S f g m p t j ∧ T ∉ C.longObligations f t

def WaitsOn (i : Fin (singleCount F)) : Prop :=
  (∃ T U, C.PatternP (X.entry i) T U ∧ (X.TailNeed i T ∨ X.TailNeed i U)) ∨
  (∃ T, C.PatternO (X.entry i) T ∧ X.TailNeed i T) ∨
  (∃ T U W Z e r, C.PatternM (X.entry i) T U W Z e r ∧ C.AtM (X.entry i) e ∧
    (X.PageNeed i W e ∨
     ((SinglePartner F (X.entry i) Z → X.PageNeed i Z e) ∧
      (SinglePartner F (X.entry i) T → X.TailNeed i T))))

theorem debt_not_common (hd : i ∈ X.debt) : ¬ C.Overlapping (X.entry i) := by
  intro ho
  have hh := (mem_filter.mp (X.debt_sub hd)).2.2.2
  rw [poolPrice,ite_eq_left ho] at hh
  linarith only [hh,min_le_right (X.directPrice i) ((667:ℝ)/8)]

include h

theorem need_tail_iff : ¬ X.Cleared X.pooled i T ↔ X.TailNeed i T := by
  constructor
  · intro hc
    unfold Cleared at hc
    push Not at hc
    obtain ⟨e,k,I,hd,⟨j,hj,hji,hm,hD⟩,hn⟩ := hc
    have hp : SinglePartner F (X.entry i) T :=
      ⟨_,X.entry_single j,fun he => hji (X.entry.injective he),hm⟩
    obtain ⟨l,hl,f,r,_,_,J⟩ := X.opposite_site h I hp
    obtain rfl := X.other_unique h I (X.incident_meets J) hl hm hji
    exact ⟨_,hj,hji,fun hh => hn ⟨_,hji,hh,hm⟩,_,_,_,I,hd,J,hD⟩
  rintro ⟨j,hj,hji,hout,e,f,k,I,hd,J,hD⟩ E
  exact hout ((X.near_iff h X.pooled I hji J).mp
    (E I hd ⟨j,hj,hji,X.incident_meets J,hD⟩))

include hi

theorem need_page_iff (A : C.AtM (X.entry i) e) (ht : T ∈ C.basicTriangles e) :
    X.Delegates X.pooled X.bookLaw i T ↔ X.PageNeed i T e := by
  constructor
  · rintro ⟨S,hs,f,g,r,J,rfl,H⟩
    have he : e ∈ X.entry i := by obtain ⟨_,_,_,_,B⟩ := A; exact B.lists.long
    have he' : e ∈ ({f,g,r} : Edges V) := by
      obtain ⟨_,_,_,_,_,hh⟩ := C.mem_basicTriangles.mp ht
      rw [hh]; simp
    have hef : e ≠ f := fun heq => disjoint_left.mp ((J.common h.feasible).separate h.feasible)
      J.first (heq ▸ he)
    have her : e ≠ r := ne_of_mem_of_not_mem
      (mem_union_left _ (IsFeasible.single_sub J.right he)) J.outer
    rw [mem_insert,mem_insert,mem_singleton] at he'
    obtain rfl := (he'.resolve_left hef).resolve_right her
    rcases H with ⟨_,hY⟩|⟨hK,k,m,a,t,j,B,hn⟩
    · exact False.elim (A.no_Y h J.flip (AtY.faces hY))
    exact ⟨_,hK,_,_,insert_comm _ _ _,A.grant h hi J.flip,_,_,_,_,_,B,hn⟩
  rintro ⟨S,hK,f,r,rfl,H,k,m,a,t,j,B,hn⟩
  refine ⟨_,mem_union_right _ hK,_,_,_,H.joined.flip,insert_comm _ _ _,
    .inr ⟨hK,k,m,a,t,j,B,?_⟩⟩
  rwa [insert_comm]

theorem debt_reasons (hd : i ∈ X.debt) (D : C.RealDesignations (X.entry i)) : X.WaitsOn i := by
  have he := (mem_filter.mp hd).2
  rcases D with ⟨T,U,A⟩|⟨T,A⟩|⟨T,U,W,Z,e,r,A,B⟩
  · refine .inl ⟨_,_,A,?_⟩
    rw [← X.need_tail_iff h,← X.need_tail_iff h]
    by_cases hT : X.Cleared X.pooled i T
    · exact .inr fun hU => he (.inl ⟨_,_,A,hT,hU⟩)
    exact .inl hT
  · exact .inr (.inl ⟨_,A,(X.need_tail_iff h).mp fun h => he (.inr (.inl ⟨_,A,h⟩))⟩)
  refine .inr (.inr ⟨_,_,_,_,_,_,A,B,?_⟩)
  rw [← X.need_page_iff h hi B (T := W) (by rw [A.lists]; simp),
      ← X.need_page_iff h hi B (T := Z) (by rw [A.lists]; simp),← X.need_tail_iff h]
  refine or_iff_not_imp_left.mpr fun hw => ⟨?_,?_⟩
  · intro hz
    exact by_contra fun hn => he (.inr (.inr ⟨_,_,_,_,_,_,A,B,hw,.inl ⟨hz,hn⟩⟩))
  exact fun ht hn => he (.inr (.inr ⟨_,_,_,_,_,_,A,B,hw,.inr ⟨ht,hn⟩⟩))

theorem debt_large {o x y : V} (hd : i ∈ X.debt) (hs : X.entry i = tri o x y)
    (A : C.OrderedLists o x y) (hl : 2 ≤ C.basicSize s(x,y))
    (hw : 2 ≤ C.basicSize s(o,x) ∨ 1 ≤ C.basicSize s(o,y)) : X.WaitsOn i := by
  have hq := A.actual h hi hl hw
  rw [← hs] at hq
  exact X.debt_reasons h hi hd (hq.resolve_left (X.debt_not_common hd))

end
end Tuza.ColorPlan.RegularIndex
