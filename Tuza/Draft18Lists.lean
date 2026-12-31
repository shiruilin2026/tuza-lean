import Tuza.Draft18All
import Tuza.Draft18Combined
import Tuza.Draft18Joined

/-! ## Simultaneous conditional short, G/Z and D′ classes, §§15–19
The assumptions about the conditional users are the geometric lists of
§§15 and 17. No marked purchases, sheets, or additional bits have to be supplied. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type j} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs)
    {E : Finset (Edges V)} (f : E → Sym2 V)
    (X : C.RegularIndex) (D : Finset (Edges V))

def geometric18 (i : E) :=
  (i.val ∉ D ∧ ∃ k, i.val = X.entry k ∧ X.GiantLong k (f i)) ∨
  (i.val ∈ D ∧ ∃ u v x z d p l t, i.val = tri u v x ∧ f i = s(u,v) ∧
    C.ThirdSpoke u v x z d ∧ C.SideBase (tri u v x) s(u,v) s(v,x) p l t ∧ t ∉ extended G F)

def shortCost18 (i : E) : ℝ := if i.val ∈ D then 205/4 else 73/2

include h hi in
theorem fromLists18 (i : E) (H : geometric18 f X D i) :
    ∃ P Y y, Tuza.ColorPlan.Short18.{v,j} C i.val (f i) P Y y (shortCost18 D i) := by
  unfold shortCost18
  rcases H with ⟨hi',k,he,hg⟩|⟨hi',u,v,x,z,d,p,l,t,he,hf,hB,hside,ht⟩
  · rw [ite_eq_right hi',he]
    exact RegularIndex.GiantLong.short18 h hg
  rw [ite_eq_left hi',he,hf]
  exact ThirdSpoke.full18 h hi hB hside ht

include h hi in
theorem simultaneousLists18 (H : ∀ i : E, geometric18 f X D i)
    (ho : ∀ i, B.single i ∉ E) (GZ : Finset (Edges V)) (L R : Edges V → Sym2 V)
    (Hgz : ∀ S ∈ GZ, C.LatePair S (L S) (R S))
    (hd : Disjoint E GZ) (he : ∀ j, B.single j ∉ GZ) :
    ∃ (U : Finset (Edges V)) (A : ∀ i : U, Front C i.val (R i.val))
      (tariff : J → ℚ),
      U ⊆ GZ ∧ Set.InjOn R ↑U ∧
      (∀ S ∈ U, ∀ T ∈ GZ, ∀ f g k, C.PriorityJoin S T f g k → f ≠ L S → g = L T) ∧
      (∀ j, tariff j = 43/4 ∨ tariff j = 12) ∧
      (∀ j ∈ B.bare, tariff j = 12) ∧
      ∀ (N M : U → Tuza.Requests.Neighbor),
      ∃ (Y : Draw19 U → C.MarkBuy) (u : Draw19 U → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) 21
        ((E.card : ℝ) + Fintype.card J + C.release.card + 3 * B.pairs.card + 2 * GZ.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + outgoing A B.requests N M +
        ((∑ j ∈ B.unmatched A, tariff j : ℚ) : ℝ) ≤
        (∑ i : E, shortCost18 D i) + 14 * C.release.card + 86 * (Fintype.card J + (GZ.card : ℝ)) ∧
      ∀ s b σ c (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        (∀ (i : E) p q, C.Incidence i.val T p q → p = f i) ∧
        (∀ S ∈ GZ, ∀ p q, C.Incidence S T p q →
          ∃ i : U, i.val = S ∧ uncovered A B.requests N M i b s T) ∧
        ∀ j p q, C.Incidence (B.single j) T p q →
          j ∈ B.unmatched A ∧ T = B.request j := by
  have hr : ∀ i : E, ∃ P Y y, Tuza.ColorPlan.Short18.{v,max v j}
      C i.val (f i) P Y y (shortCost18 D i) :=
    fun i => fromLists18 h hi f X D i (H i)
  choose P Y y hw using hr
  exact B.together18 h hi f (shortCost18 D) P Y y hw ho GZ L R Hgz hd he

end
end Tuza.ColorPlan.Draft19.Batch
