import Tuza.PageOrdinary
import Tuza.PendingCases
import Tuza.ZGeometry

/-! # A fan with two single partners admits a retained pair of designations. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


open Tuza.Requests
variable (P : X.Plans)

variable (D : Finset (Edges V))

variable {U W : Edges V} {o x y u : V} {g t p q : Sym2 V}

include h

theorem pair_clear (hu : {U} ∈ F) (hne : U ≠ X.entry i)
    (hm : ¬ Disjoint T U) (hd : ¬ C.Dispensable U T) : X.Cleared ∅ i T := by
  obtain ⟨j,rfl⟩ := (X.mem _).mp hu
  rintro a b I _ ⟨l,_,hl,ht,hD⟩
  obtain rfl := X.other_unique h I hm (fun he => hne (congrArg X.entry he)) ht hl
  exact False.elim (hd hD)

theorem join_clear (J : C.PriorityJoin (X.entry i) U e f r)
    (hd : ¬ C.Dispensable U {e,f,r}) :
    SinglePartner F (X.entry i) {e,f,r} ∧ X.Cleared ∅ i {e,f,r} := by
  have hne := (J.common h.feasible).ne.symm
  have hm : ¬ Disjoint ({e,f,r} : Edges V) U := not_disjoint_iff.mpr ⟨_,by simp,J.second⟩
  exact ⟨⟨_,J.right,hne,hm⟩,X.pair_clear h J.right hne hm hd⟩

include hi in
theorem fan_kept (he : X.entry i = tri o x y) (A : C.ClassZ o x y u) :
    X.KeptPatterns i := by
  have hs := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  have hn := tri_distinct hs
  obtain ⟨T,U,J,H,_⟩ := A.requests h
  have hd := (A.opposite h hi J (by rw [ne_eq,Sym2.eq_iff]; grind only)).2.2
  have hd' := (A.opposite h hi H (by rw [ne_eq,Sym2.eq_iff]; grind only)).2.2
  rw [← he] at J H
  obtain ⟨ht,ht'⟩ := X.join_clear h J hd
  obtain ⟨hu,hu'⟩ := X.join_clear h H hd'
  have hp := (A.primary h).payment h (A.flip.primary h) A.single (by simp [tri])
    (tip_edge _ _ _) (by rw [ne_eq,Sym2.eq_iff]; grind only)
  refine .inl ⟨_,_,⟨ht,hu,s(x,y),s(o,u),triangle_subset_edges G hs (by simp [tri]),
    ⟨_,_,hp⟩,?_⟩,ht',hu'⟩
  intro R e k I
  rw [he] at I
  rcases A.lengths.contact_cases h A.single I with ⟨rfl,rfl⟩|rfl|⟨rfl,rfl⟩
  · exact .inr (.inl rfl)
  · exact .inl rfl
  exact .inr (.inr rfl)

end
end Tuza.ColorPlan.RegularIndex

