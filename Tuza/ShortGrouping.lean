import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

/-! # Grouping by a red edge or a spoke (§15)

Minimize the vertex cover first. On either side Hall's condition holds
from its covered vertices to the uncovered vertices on the other side.
The resulting two matchings are disjoint and saturate the cover.
-/

namespace Tuza
open Finset
open scoped Classical
variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β] {D : Finset ι} {r : ι → α} {a : ι → β}

/-- Each contact gets one of its two labels. At every used label
there is a representative, and these representatives have pairwise
distinct reds and pairwise distinct spokes. -/
structure ShortGrouping (D : Finset ι) (r : ι → α) (a : ι → β) where
  label : ι → α ⊕ β
  valid : ∀ i ∈ D, label i = .inl (r i) ∨ label i = .inr (a i)
  matched : Finset ι
  sub : matched ⊆ D
  hit : ∀ i ∈ D, ∃ j ∈ matched, label i = label j
  red : Set.InjOn r ↑matched
  spoke : Set.InjOn a ↑matched

namespace ShortGrouping
private def covers (D : Finset ι) (r : ι → α) (a : ι → β)
    (L : Finset α) (R : Finset β) := ∀ i ∈ D, r i ∈ L ∨ a i ∈ R

omit [Fintype β] in
private theorem saturate {L : Finset α} {R : Finset β} (h : covers D r a L R)
    (hm : ∀ A B, covers D r a A B → L.card + R.card ≤ A.card + B.card) :
    ∃ f : L → ι, (∀ x, f x ∈ D ∧ r (f x) = x.val ∧ a (f x) ∉ R) ∧
      Function.Injective (a ∘ f) := by
  let N : L → Finset β := fun x => (D.filter fun i => r i = x.val).image a \ R
  have hh : ∀ S : Finset L, S.card ≤ (S.biUnion N).card := by
    intro S
    let P := S.image Subtype.val
    have hp : P ⊆ L := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact x.property
    have hc : covers D r a (L \ P) (R ∪ S.biUnion N) := by
      intro i hi
      by_cases hb : a i ∈ R
      · exact .inr (mem_union_left _ hb)
      have hl := (h _ hi).resolve_right hb
      by_cases ht : r i ∈ P
      · obtain ⟨x,hx,hx'⟩ := mem_image.mp ht
        exact .inr (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,
          mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx'.symm⟩,rfl⟩,hb⟩⟩))
      exact .inl (mem_sdiff.mpr ⟨hl,ht⟩)
    have h₁ := hm _ _ hc
    have h₂ := card_union_le R (S.biUnion N)
    have h₃ := card_le_card hp
    have h₄ : P.card = S.card := card_image_of_injective _ Subtype.val_injective
    rw [card_sdiff_of_subset hp] at h₁
    omega
  obtain ⟨g,hg,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hh
  have aux (x : L) : ∃ i, i ∈ D ∧ r i = x.val ∧ a i = g x := by
    obtain ⟨i,hi,he⟩ := mem_image.mp (mem_sdiff.mp (hf x)).1
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,he⟩
  choose f hD hr ha using aux
  exact ⟨f,fun x => ⟨hD x,hr x,by rw [ha]; exact (mem_sdiff.mp (hf x)).2⟩,
    fun x y he => hg ((ha x).symm.trans (he.trans (ha y)))⟩

theorem exists_grouping (D : Finset ι) (r : ι → α) (a : ι → β) :
    Nonempty (ShortGrouping D r a) := by
  let W := (univ : Finset (Finset α × Finset β)).filter fun X => covers D r a X.1 X.2
  have hw : W.Nonempty := ⟨(univ,∅),mem_filter.mpr ⟨mem_univ _,fun _ _ => .inl (mem_univ _)⟩⟩
  obtain ⟨⟨L,R⟩,hW,hmin⟩ := exists_min_image W (fun X => X.1.card + X.2.card) hw
  have hc : covers D r a L R := (mem_filter.mp hW).2
  have hm (A B) (h : covers D r a A B) : L.card + R.card ≤ A.card + B.card :=
    hmin (A,B) (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨f,hf,hfa⟩ := saturate hc hm
  have hc' : covers D a r R L := fun i hi => (hc i hi).symm
  obtain ⟨g,hg,hgr⟩ := saturate hc' (fun A B h => by
    rw [Nat.add_comm,Nat.add_comm A.card]
    exact hm B A (fun i hi => (h i hi).symm))
  let M : Finset ι := L.attach.image f ∪ R.attach.image g
  have hM (i) : i ∈ M ↔ (∃ x, f x = i) ∨ (∃ y, g y = i) := by simp [M]
  have hL (x) : r (f x) ∈ L := (hf x).2.1.symm ▸ x.property
  have hR (y) : a (g y) ∈ R := (hg y).2.1.symm ▸ y.property
  refine ⟨⟨fun i => if r i ∈ L then .inl (r i) else .inr (a i),
    fun i _ => by split <;> simp,M,?_,?_,?_,?_⟩⟩
  · intro i hi
    rcases (hM i).mp hi with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (hf x).1
    exact (hg y).1
  · intro i hi
    by_cases hl : r i ∈ L
    · let x : L := ⟨r i,hl⟩
      exact ⟨f x,(hM _).mpr (.inl ⟨x,rfl⟩),by simp [hl,(hf x).2.1,x]⟩
    let y : R := ⟨a i,(hc i hi).resolve_left hl⟩
    exact ⟨g y,(hM _).mpr (.inr ⟨y,rfl⟩),by simp [hl,(hg y).2.2,(hg y).2.1,y]⟩
  · intro i hi j hj he
    rcases (hM i).mp hi with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases (hM j).mp hj with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact congrArg f (Subtype.ext ((hf x).2.1.symm.trans (he.trans (hf y).2.1)))
    · exact ((hg y).2.2 (he ▸ hL x)).elim
    · exact ((hg x).2.2 (he.symm ▸ hL y)).elim
    exact congrArg g (hgr he)
  intro i hi j hj he
  rcases (hM i).mp hi with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases (hM j).mp hj with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact congrArg f (hfa he)
  · exact ((hf x).2.2 (he.symm ▸ hR y)).elim
  · exact ((hf y).2.2 (he ▸ hR x)).elim
  exact congrArg g (Subtype.ext ((hg x).2.1.symm.trans (he.trans (hg y).2.1)))

omit [Fintype α] [Fintype β]
variable (M : ShortGrouping D r a)

def group (x : α ⊕ β) := D.filter fun i => M.label i = x

theorem unique_matched {x} (hx : x ∈ D.image M.label) :
    ∃! j, j ∈ M.matched ∧ M.label j = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,he⟩ := M.hit i hi
  refine ⟨j,⟨hj,he.symm⟩,?_⟩
  rintro k ⟨hk,hk'⟩
  have ha := hk'.trans he
  rcases M.valid _ (M.sub hk) with h₁|h₁ <;> rcases M.valid _ (M.sub hj) with h₂|h₂ <;>
    rw [h₁,h₂] at ha
  · exact M.red hk hj (Sum.inl.inj ha)
  · cases ha
  · cases ha
  exact M.spoke hk hj (Sum.inr.inj ha)

/-- First discard larger groups, then any priority prepayments. -/
noncomputable def eligible (P : Finset ι) : Finset ι := by
  classical
  exact D.filter fun i => i ∉ P ∧ (M.group (M.label i)).card = 1

theorem eligible_sub (P : Finset ι) : M.eligible P ⊆ M.matched := by
  intro i hi
  obtain ⟨hi,_,hc⟩ := mem_filter.mp hi
  obtain ⟨j,hj,hh⟩ := M.hit _ hi
  have he : i = j := card_le_one.mp hc.le _ (mem_filter.mpr ⟨hi,rfl⟩) _
    (mem_filter.mpr ⟨M.sub hj,hh.symm⟩)
  exact he.symm ▸ hj

theorem distinct (P : Finset ι) :
    Set.InjOn r ↑(M.eligible P) ∧ Set.InjOn a ↑(M.eligible P) :=
  ⟨fun _ hi _ hj => M.red (M.eligible_sub _ hi) (M.eligible_sub _ hj),
    fun _ hi _ hj => M.spoke (M.eligible_sub _ hi) (M.eligible_sub _ hj)⟩

theorem same_red {x} {i} (hi : i ∈ M.group (.inl x)) : r i = x := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rcases M.valid _ hi with h|h <;> rw [h] at he
  · exact Sum.inl.inj he
  cases he

theorem same_spoke {x} {i} (hi : i ∈ M.group (.inr x)) : a i = x := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rcases M.valid _ hi with h|h <;> rw [h] at he
  · cases he
  exact Sum.inr.inj he

end ShortGrouping
end Tuza
