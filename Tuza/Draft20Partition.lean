import Tuza.Draft14Average
import Tuza.LocalCarePages
import Tuza.MarkEmbed

/-! # §§14–15, 20, 22. Partition for the common priority assignment

The team handles Y, K, and every single with at most one nonempty
basic demand. We take an ordinary row only outside this team. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)

namespace Draft14
open Tuza.Requests
open Tuza.Credits (Permission bit)
variable (D : Finset (Fin (singleCount F))) {i j : Fin (singleCount F)}
    {T R W Z : Edges V} {e f r k : Sym2 V}

variable (L : C.KLabels X.shortMembers)


def team := X.further.filter fun i => X.entry i ∈ X.mainGroup
def early := family X \ team X
def late := rest X \ team X
def extra := X.further \ (X.unsettled ∪ team X)

theorem in_team : i ∈ team X ↔ X.entry i ∈ X.mainGroup := by
  refine ⟨fun hm => (mem_filter.mp hm).2,fun he => mem_filter.mpr ⟨?_,he⟩⟩
  obtain ⟨j,hj,hq⟩ := mem_image.mp (X.main_sub he)
  rwa [←X.entry.injective hq]

theorem team_size : (team X).card = X.mainGroup.card := by
  have he : (team X).image X.entry = X.mainGroup := by
    apply Subset.antisymm
    · rintro T ht
      obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
      exact (in_team X).mp hi'
    intro T ht
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (X.main_sub ht)
    exact mem_image_of_mem _ ((in_team X).mpr ht)
  rw [←he,card_image_of_injective _ X.entry.injective]

theorem early_out (hm : i ∈ early X) : i ∈ X.outsiders X.mainGroup := by
  obtain ⟨hd,ht⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨unpaid X (subset X hd),mt (in_team X).mpr ht⟩

theorem late_out (hm : i ∈ late X) : i ∈ X.outsiders X.mainGroup := by
  obtain ⟨hd,ht⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨unpaid X (mem_sdiff.mp hd).1,mt (in_team X).mpr ht⟩

include h hi in
theorem later_cases (hm : i ∈ late X) :
    (∃ a x y, X.entry i = tri a x y ∧ C.OrderedLists a x y ∧
      1 ≤ C.basicSize s(a,x) ∧ tailLengths (C := C) a x y) ∨
    (∃ a x y u, X.entry i = tri a x y ∧ C.UniqueFan a x y u ∧
      InSingle F s(x,u) ∧ InSingle F s(y,u)) := by
  obtain ⟨hf,hn⟩ := mem_filter.mp (late_out X hm)
  rw [X.main_eq] at hn
  rcases remaining X h hi (mem_sdiff.mp hm).1 with ⟨a,x,y,he,H,hp⟩|⟨a,x,y,u,he,A,hc⟩
  · refine .inl ⟨a,x,y,he,H,?_,hp⟩
    by_contra! h0
    apply hn
    apply mem_union_right
    rw [he]
    have hx := card_eq_zero.mp (show (C.basicTriangles s(a,x)).card = 0 from
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0))
    have hy := card_eq_zero.mp (show (C.basicTriangles s(a,y)).card = 0 from
      Nat.eq_zero_of_le_zero (H.short.trans (Nat.le_of_lt_succ h0)))
    refine mem_filter.mpr ⟨(h.feasible.valid _ H.weak.1).subset (mem_singleton_self _),H.weak,?_⟩
    intro e he f hf hne
    simp only [tri,mem_insert,mem_singleton] at he hf
    grind
  rcases hc with ⟨P,Q,H,hpq⟩|H
  · exact (hn (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_image_of_mem _ hf,s(x,y),a,x,y,u,P,Q,he,rfl,A.lengths,H,hpq⟩)))).elim
  exact .inr ⟨a,x,y,u,he,A,H⟩

def permitTeam (w : JointDraw V) : Supply F :=
  fun i T => selectHead _ (fun w => ¬ X.Delegates X.mainGroup (X.allRule L w) i T) w

include h in
theorem mean_team : MeanSupply X (early X) (permitTeam X L) := by
  intro i hm _ e A T ht _ _ _
  have ho := X.safe_draw h L (early_out X hm) A ht
  unfold OpenHalf at ho
  unfold permitTeam
  rw [selection_units]
  linarith only [ho]

theorem labels [Nonempty V] : Nonempty (C.KLabels X.shortMembers) := by
  obtain ⟨L⟩ := X.choose_K
  exact ⟨⟨L.red,L.spoke,L.short,L.long,fun S hs => L.valid S (mem_sdiff.mp hs).1⟩⟩

end Draft14
end
end Tuza.ColorPlan.RegularIndex
