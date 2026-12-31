import Tuza.Draft19Restricted
/-! ## Selecting the affected users from the actual priority inbox -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}

theorem select (R : B.Setup h P) (Y : C.ScarceTable)
    (Q : C.scarceSites → Finset (Sym2 V)) (D : Finset J) (hd : D ⊆ B.singlesLeft)
    (Z : D → C.Short19Request)
    (hs : ∀ i : D, (Z i).source = B.single i)
    (ht : ∀ i : D, (Z i).contact = B.request i)
    (hm : ∀ i, (Z i).red ∈ Q (Z i).dest) :
    ∃ A : R.Affected Y Q, A.senders ⊆ D ∧
      ∀ i : D, i.val ∉ A.senders →
        (Y.rate (Z i).dest).shortPrice (Q (Z i).dest).card ≤ R.tariff i := by
  let S := D.filter fun j => ∃ i : D, i.val = j ∧
    R.tariff i = 43/4 ∧ Y.rate (Z i).dest = .C4 ∧ Q (Z i).dest = {(Z i).red}
  have hu : S ⊆ D := filter_subset _ _
  let f (i : S) : D := ⟨i.val,hu i.property⟩
  have hp (i : S) : R.tariff i = 43/4 ∧ Y.rate (Z (f i)).dest = .C4 ∧
      Q (Z (f i)).dest = {(Z (f i)).red} := by
    obtain ⟨j,hj,hh⟩ := (mem_filter.mp i.property).2
    obtain rfl : j = f i := Subtype.ext hj
    exact hh
  refine ⟨⟨S,fun i => Z (f i),hu.trans hd,fun i => (hp i).1,fun i => hs (f i),
    fun i => ht (f i),fun i => (hp i).2.1,fun i => (hp i).2.2⟩,hu,?_⟩
  intro i hn
  rcases R.tariff_values i with he|he
  · rw [he]
    have hc : Y.rate (Z i).dest = .C4 → 2 ≤ (Q (Z i).dest).card := by
      intro hr
      by_contra hlt
      obtain ⟨r,hr'⟩ := card_eq_one.mp
        (show (Q (Z i).dest).card = 1 by
          have := card_pos.mpr (show (Q (Z i).dest).Nonempty from ⟨_,hm i⟩)
          omega)
      have hh := hm i
      rw [hr',mem_singleton] at hh
      exact hn (mem_filter.mpr ⟨i.property,i,rfl,he,hr,by rw [hr',hh]⟩)
    cases hq : Y.rate (Z i).dest <;>
      norm_num [ScarceRate.shortPrice,ScarceRate.shortNeighbor,Tuza.Requests.routine]
    simp [hc hq]
  rw [he]
  exact (ScarceRate.short_bounds _ _).2

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
