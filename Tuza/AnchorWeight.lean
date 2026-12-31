import Tuza.DetachedBills

/-! # A single weighted packing controlling the excess -/
namespace Tuza
open Finset Sym2 FullCut Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F B O : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S : Edges V}

/-- Eligible triangles either anchor a book themselves or are edge-disjoint
from an anchor and linked to it by a triangle meeting both. -/
def linkedRegion (G : SimpleGraph V) := (triangles G).filter fun S =>
  IsAnchor G S ∨ AcrossAnchor G S

def wideAnchor (G : SimpleGraph V) (S : Edges V) :=
  IsAnchor G S ∧ 21 < (ColorPlan.contactVertices G S).card

def anchorCost (G : SimpleGraph V) (S : Edges V) : ℕ :=
  31 + if wideAnchor G S then 29 else 0

def anchorWeight (G : SimpleGraph V) (P : PageGroup (Sym2 V)) : ℕ := ∑ S ∈ P, anchorCost G S

def packingWeight (G : SimpleGraph V) : ℕ :=
  ((linkedRegion G).powerset.filter (IsPacking (linkedRegion G))).sup (anchorWeight G)

theorem weight_le {P : PageGroup (Sym2 V)} (hp : IsPacking (linkedRegion G) P) :
    anchorWeight G P ≤ packingWeight G :=
  le_sup (f := anchorWeight G) (mem_filter.mpr ⟨mem_powerset.mpr hp.1,hp⟩)

theorem weight_attained (G : SimpleGraph V) :
    ∃ P, IsPacking (linkedRegion G) P ∧ anchorWeight G P = packingWeight G := by
  have hp : IsPacking (linkedRegion G) ∅ := by simp [IsPacking]
  have hh : ((linkedRegion G).powerset.filter (IsPacking (linkedRegion G))).Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr hp.1,hp⟩⟩
  obtain ⟨P,hP,hc⟩ := exists_mem_eq_sup _ hh (anchorWeight G)
  exact ⟨P,(mem_filter.mp hP).2,hc.symm⟩

theorem linked_sub (G : SimpleGraph V) : linkedRegion G ⊆ anchorRegion G := by
  intro S hs
  obtain ⟨ht,hm⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨ht,?_⟩
  rcases hm with ⟨f,d,ha⟩|⟨U,⟨f,d,ha⟩,_,hh⟩
  · exact ⟨_,_,_,ha,.inl rfl⟩
  exact ⟨_,_,_,ha,.inr hh⟩

theorem weight_formula (G : SimpleGraph V) (P : PageGroup (Sym2 V)) :
    anchorWeight G P = 31 * P.card + 29 * (P.filter (wideAnchor G)).card := by
  simp only [anchorWeight,anchorCost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    mul_comm _ 29,mul_comm _ 31]

theorem weight_comparison (G : SimpleGraph V) :
    packingWeight G ≤ 31 * nu (anchorRegion G) + 29 * nu (wideRegion G) := by
  obtain ⟨P,hP,hc⟩ := weight_attained G
  have h : IsPacking (anchorRegion G) P := ⟨hP.1.trans (linked_sub G),hP.2⟩
  have hs : P.filter (wideAnchor G) ⊆ P := filter_subset _ _
  have hw : IsPacking (wideRegion G) (P.filter (wideAnchor G)) := by
    refine ⟨fun S hm => mem_filter.mpr ⟨h.1 (hs hm),(mem_filter.mp hm).2.2⟩,?_⟩
    exact fun _ ht _ hu => h.2 (hs ht) (hs hu)
  rw [← hc,weight_formula]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h.card_le) (Nat.mul_le_mul_left _ hw.card_le)

end
end Tuza

