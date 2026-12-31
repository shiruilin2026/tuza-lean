import Tuza.Direct15Priority
import Tuza.Direct22Matches

/-! ## §§14, 15, 19. Common permissions for the long M contacts

A long M facing one of the other buyers uses the priority of its own edge.
A request from D′, G or Z uses the first half of its contact draw. The two
rules have disjoint domains by uniqueness of the opposite single. -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 Direct15
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {T : Edges V} {f g r : Sym2 V} {i j : Fin (singleCount F)}

namespace Groups
variable {L : Groups X}

def ForEarly (L : Groups X) (v₀ : JointDraw V → Supply F) : Prop :=
  MeanSupply X (early X) v₀ ∧
  (∀ i ∈ late X, X.entry i ∈ L.other → ∀ f, Direct15.AgainstM X v₀ i f) ∧
  (∀ i ∈ early X, ∀ j ∈ late X, ∀ f g r, C.PriorityJoin (X.entry j) (X.entry i) f g r →
    L.sent {f,g,r} → ∀ w s, v₀ w i {f,g,r} true s → (s {f,g,r}).val < 36)

theorem sent_source (h : IsOptimal (triangles G) F) (hs : L.sent T) :
    ∃ z : Ends X T, z.i ∈ late X ∧ X.entry z.i ∉ L.other := by
  obtain ⟨S,m,H⟩ := hs
  have hm : S ∈ L.primes ∪ L.gz := by
    rcases H.view with ⟨a,_,rfl,_⟩|⟨a,rfl,_⟩
    · exact mem_union_left _ a.property
    exact mem_union_right _ a.property
  have hn : S ∈ (late X).image X.entry := by
    rw [L.total]
    exact (mem_union.mp hm).elim (mem_union_left _)
      (fun hx => mem_union_right _ (mem_union_right _ hx))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨z,rfl⟩ := H.ends h
  refine ⟨z,hi,fun he => ?_⟩
  rcases mem_union.mp hm with ha|ha
  · exact disjoint_left.mp L.hd ha (mem_union_left _ (mem_union_left _ he))
  exact disjoint_left.mp L.hb (mem_union_left _ he) ha

theorem sent_not_other (h : IsOptimal (triangles G) F) (hi : i ∈ early X)
    (J : C.PriorityJoin (X.entry j) (X.entry i) f g r) (hs : L.sent {f,g,r}) :
    X.entry j ∉ L.other := by
  obtain ⟨z,hl,hn⟩ := sent_source h hs
  let y : Ends X {f,g,r} := ⟨j,i,f,g,r,J,rfl⟩
  have he : z.i = j ∨ z.i = i := y.owner h z.meet
  have ne : z.i ≠ i := fun he => disjoint_left.mp
    (Direct15.Pair.separated (E := late X) (Subset.refl _)) hi (he ▸ hl)
  rw [←he.resolve_right ne]
  exact hn

theorem early_exists (h : IsOptimal (triangles G) F) (L : Groups X) :
    ∃ v₀, L.ForEarly v₀ := by
  let Sel := fun i (_ : Sym2 V) => X.entry i ∈ L.other
  let U : JointDraw V → Supply F := fun _ _ => splitRule (fun _ => true)
  have hu : MeanSupply X (early X) U := by
    intro i _ _ e _ T _ _ _ _
    simp only [U,split_heads,Fintype.expect_const,le_refl]
  refine ⟨priorityM Sel X U,priorityM_mean h Sel hu,?_,?_⟩
  · intro i hi hm f
    exact priorityM_apply Sel hi hm
  intro i hi j _ f g r J hs w s ha
  have hn : ¬meetsM Sel X i {f,g,r} := by
    rintro ⟨o,_,f',g',r',ho,H,he⟩
    exact sent_not_other h hi H (he ▸ hs) ho
  rw [priorityM,ite_eq_right hn] at ha
  exact ha

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

