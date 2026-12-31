import Tuza.UnsharedArms

/-! # The equal-red alternative determines the opposing single (§15.1) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

namespace SameShort
variable {g' k' b' : Sym2 V} {j' : PageGroup (Sym2 V)}
    (B : C.ShortSpoke T g k b r j) (B' : C.ShortSpoke X g' k' b' r j')
    (hf : IsFeasible (triangles G) F) (hd : d ∉ core (F \ C.B))

include hf hd in
theorem spoke_unique (H : C.Opposed d s(y, z)) (H' : C.Opposed d s(x, z))
    (hb : C.OrdinarySpoke s(y, z)) (hb' : C.OrdinarySpoke s(x, z))
    (hy : y ∉ d) (hx : x ∉ d) : y = x := by
  by_cases hz : z ∈ d
  · obtain ⟨w, rfl⟩ : ∃ w, d = s(z, w) := by
      induction d using Sym2.ind with | h u v =>
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, eq_swap⟩
    have ho := H.ordinary
    have ho' := H'.ordinary
    rw [Sym2.eq_swap (a := y) (b := z)] at ho
    rw [Sym2.eq_swap (a := x) (b := z)] at ho'
    exact (hf.mono sdiff_subset).opposed_unique ho ho' hd hb.rev.off_ordinary_core
      hb'.rev.off_ordinary_core (hb.adj hf).ne.symm (hb'.adj hf).ne.symm
  have paired {y : V} (A : C.Opposed d s(y, z)) (hy : y ∉ d) : C.Paired d s(y, z) := by
    obtain ⟨j, hj, hdj, hbj, _⟩ := A
    refine ⟨?_, j, mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩,
      zone_mem_of_support hdj, zone_mem_of_support hbj⟩
    intro u hu hu'
    rcases Sym2.mem_iff.mp hu' with rfl|rfl
    · exact hy hu
    exact hz hu
  have he := (paired H hy).unique hf (paired H' hx)
  rw [Sym2.eq_iff] at he
  grind only

include hf hd B B' in
theorem unique (H : C.SameShort f g k r b d) (H' : C.SameShort f g' k' r b' d) : T = X := by
  obtain ⟨⟨u, z, y, hu, _, hz, rfl, rfl, rfl, hy⟩, ho, _⟩ := H
  obtain ⟨⟨u', z', x, hu', _, _, he, rfl, rfl, hx⟩, ho', _⟩ := H'
  obtain ⟨rfl, rfl⟩ := (Sym2.eq_iff.mp he).resolve_right fun hh => hz (hh.2.symm ▸ hu')
  obtain rfl := spoke_unique hf hd ho ho' B.ordinary B'.ordinary hy hx
  exact singleton_injective (hf.owner B.single B'.single
    (by simpa using B.second : s(u, y) ∈ _) (by simpa using B'.second))

include hf hd in
theorem count (D : Finset (Finset (Sym2 V)))
    (he : ∀ T ∈ D, ∃ g k b j, C.ShortSpoke T g k b r j ∧ C.SameShort f g k r b d) :
    D.card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨_, _, _, _, B, H⟩ := he S hs
  obtain ⟨_, _, _, _, B', H'⟩ := he T ht
  exact H.unique B B' hf hd H'

end SameShort
end Tuza.ColorPlan
