import Tuza.Draft21Reduce

/-! §§14 and 21, the actual family of sites.  The only remaining
two-singleton rows have a D′ client.  The class P exception from the
common-tip case has already been removed by the filter of §14. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}


namespace Draft21
variable (X : C.RegularIndex) (K : C.BlockKit) (L : X.Plans)
    {i : Fin (singleCount F)}

def sites := (Draft14.rest X).filter fun i =>
  (∃ e f g r s, C.ShortDuo (X.entry i) e f g r s) ∧ ¬ C.DuoPrime (X.entry i)

def left := Draft14.rest X \ sites X

theorem outside : sites X ⊆ X.outsideSites :=
  ((filter_subset _ _).trans sdiff_subset).trans ((Draft14.unpaid X).trans X.further_outside)

theorem apart : Disjoint (Draft14.family X) (sites X) :=
  disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_filter.mp hj).1).2 hi

include h hi in
theorem make : Nonempty (X.DraftFamily K (sites X)) := by
  refine ⟨⟨fun i => Classical.choice ?_⟩⟩
  obtain ⟨hr,⟨_,_,_,_,_,D⟩,hp⟩ := mem_filter.mp i.property
  have hm : ¬ ∃ T R, C.PatternP (X.entry i) T R ∧
      OpenTriad G F T ∧ OpenTriad G F R := fun hs =>
    (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,.inr (.inl hs)⟩)
  exact (D.residual_outcome h hi K hp hm).row

include h in
theorem prime (hm : i ∈ left X) {a x y : V} (he : X.entry i = tri a x y)
    (hl : C.basicSize s(x,y) = 1) (hf : C.basicSize s(a,x) = 1)
    (hg : C.basicSize s(a,y) = 0) : Nonempty (Draft19.Client C (X.entry i)) := by
  have hs := X.entry_single i
  rw [he] at hs
  have ht := tri_distinct ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  have hm' : C.DuoPrime (X.entry i) := by
    by_contra hp
    apply (mem_sdiff.mp hm).2
    refine mem_filter.mpr ⟨(mem_sdiff.mp hm).1,?_,hp⟩
    rw [he]
    obtain ⟨r,s,H⟩ := ShortDuo.of_counts hs (e := s(x,y)) (f := s(a,x)) (g := s(a,y))
      (by simp [tri]) (by simp [tri]) (by simp [tri])
      (by rw [ne_eq,Sym2.eq_iff]; grind only)
      (by rw [ne_eq,Sym2.eq_iff]; grind only)
      (by rw [ne_eq,Sym2.eq_iff]; grind only) hl hf hg
    exact ⟨_,_,_,r,s,H⟩
  exact hm'.client h

set_option maxHeartbeats 500000 in
include h hi in
theorem remaining (hm : i ∈ left X) :
    Nonempty (Draft19.Client C (X.entry i)) ∨
    (∃ a x y, X.entry i = tri a x y ∧ C.OrderedLists a x y ∧
      ((2 ≤ C.basicSize s(x,y) ∧ C.basicSize s(a,x) = 1 ∧ C.basicSize s(a,y) = 0) ∨
       (C.basicSize s(x,y) = 1 ∧ C.basicSize s(a,x) = 1 ∧ C.basicSize s(a,y) = 1) ∨
       (C.basicSize s(a,x) = 0 ∧ C.basicSize s(a,y) = 0))) ∨
    (∃ a x y u, X.entry i = tri a x y ∧ C.UniqueFan a x y u ∧
      ((∃ P Q, C.SpokeFan a x y u P Q ∧ P ≠ Q) ∨
        (InSingle F s(x,u) ∧ InSingle F s(y,u)))) := by
  rcases Draft14.remaining X h hi (mem_sdiff.mp hm).1 with ⟨a,x,y,he,H,hh⟩|hh
  · rcases hh with ha|hb|⟨hl,hf,hg⟩|hd
    · exact .inr (.inl ⟨a,x,y,he,H,.inl ha⟩)
    · exact .inr (.inl ⟨a,x,y,he,H,.inr (.inl hb)⟩)
    · exact .inl (prime h X hm he hl hf hg)
    exact .inr (.inl ⟨a,x,y,he,H,.inr (.inr hd)⟩)
  exact .inr (.inr hh)

variable {J : Type*} [Fintype J] {D : C.TicketSheet J}

include h hi in
theorem combined (A : X.DraftFamily K (sites X)) (ha : A.Registered D)
    (hf : ∀ i ∈ Draft14.family X, ∀ j, (D.row j).role = .both → (D.row j).demand ∉ X.entry i) :
    ∃ Q Y u, ((A.ordinary h hi).route h hi (outside X)).Combined L D h hi
      (Draft14.family X) (fun i T => splitRule (X.splitSide i) T) Q Y u :=
  DraftFamily.Permissions.standard h hi L A (outside X)
    ((Draft14.subset X).trans ((Draft14.unpaid X).trans X.further_outside))
    (apart X) ha hf (fun _ hi => (mem_filter.mp hi).2) (Draft14.enough X _)

end Draft21
end
end Tuza.ColorPlan.RegularIndex
