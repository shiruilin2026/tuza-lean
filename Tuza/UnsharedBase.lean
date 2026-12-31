import Tuza.MergedMixed
import Tuza.ShortSpoke
import Tuza.RegularOpposite
import Tuza.OpposingSpoke
import Tuza.OpposingBase

/-! # Long and short base contacts in §15 -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

theorem ShortSpoke.side_contact (A : C.ShortSpoke S f e a r i) : C.SideContact S f e a r :=
  ⟨A.second, A.diff.symm, A.triangle, ⟨_, A.book, A.spoke⟩, .inl A.outer⟩

theorem Giant.short_spoke (A : C.Giant S f e m a r i) (hf : IsFeasible (triangles G) F) :
    C.ShortSpoke S f e a r i :=
  ⟨A.single, A.first, A.second, (A.distinct hf).1, A.book, A.spoke, A.off,
    A.outer, A.triangle, A.unique⟩

theorem Calls.in_supplement (A : C.Calls f d) (hf : IsFeasible (triangles G) F)
    (B : C.OrdinarySpoke d) : d ∈ supplement G F := by
  obtain ⟨_, hi, _, hd⟩ := A
  obtain ⟨hi, hic⟩ := mem_filter.mp (C.ordinary hi)
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_, mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hic⟩, hd⟩,
    B.off_core hf (show F \ C.B ⊆ F from sdiff_subset)⟩

theorem Paired.at_ordinary (A : C.Paired d l) (hf : IsFeasible (triangles G) F)
    (hi : i ∈ books (F \ C.B)) (hd : d ∈ support i) : l ∈ support i := by
  obtain ⟨j, hj, hdj, hlj⟩ := A.target
  obtain ⟨hi, hni⟩ := mem_sdiff.mp (mem_filter.mp hi).1
  obtain rfl := zone_owner hf hi (mem_filter.mp hj).1 (zone_mem_of_support hd) hdj
  simpa [zone, hni] using hlj

theorem Opposed.ordinary (A : C.Opposed d l) : Tuza.Opposed (F \ C.B) d l := by
  obtain ⟨i, hi, H⟩ := A
  exact ⟨_, (mem_filter.mp hi).1, H⟩

namespace Giant
variable (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l)
    (hl : l ∉ extended G F)
include A h

theorem long_class (ht : C.ExteriorOption f t) : t = r := by
  obtain ⟨b, d', hb, hh⟩ := ht.triangle
  exact C.base_spoke_class h A.single A.first A.second (A.distinct h.feasible).1
    hh A.triangle rfl rfl hb (.inl ht.1) (.inl ⟨ht.1, rfl⟩) A.tag
    (mem_sdiff.mp A.ordinary.nonbase).1 A.off

omit h in
theorem no_other_basic (hp : p ∈ S) (hne : p ≠ f) (ht : C.BasicKey p t) : t = r := by
  rw [A.face, mem_insert, mem_insert, mem_singleton] at hp
  rcases hp.resolve_left hne with rfl|rfl
  · exact A.unique t ht
  exact (A.empty t ht).elim

include U hl

theorem long_ne (ht : C.ExteriorOption f t) : l ≠ r := by
  obtain rfl := A.long_class h ht
  rintro rfl
  by_cases hp : p = e
  · subst p
    exact C.basic_not_base h A.single A.second A.basic (U.exterior hl).2
  exact C.exterior_pair h A.single A.first A.second U.edge (A.distinct h.feasible).1
    U.other.symm (Ne.symm hp) (.inr ht.2) A.basic.any (.inr (U.exterior hl).2) hl

include hinj in
theorem long_pair (ht : C.ExteriorOption f t) :
    ∃ b d', C.Calls b d' ∧ {f, b, r} ∈ triangles G ∧ C.Paired d d' ∧ Apart q b := by
  have hn := A.long_ne h U hl ht
  have hr := A.long_class h ht
  subst t
  obtain ⟨b, d', hb, hh⟩ := ht.triangle
  exact ⟨b, d', hb, hh, C.two_base_contacts_apart h hinj A.single U.edge A.first U.other
    U.triangle hh rfl rfl U.call hb U.red (.inl A.outer) (.inl ⟨hl, rfl⟩) A.tag hn⟩

include hinj in
theorem long_supplement (ht : C.ExteriorOption f t)
    (hj : j ∈ books (F \ C.B)) (hd : d ∈ support j) :
    ∃ d' ∈ support j, Apart d d' ∧ d' ∈ supplement G F := by
  obtain ⟨_, d', hb, _, P, _⟩ := A.long_pair h hinj U hl ht
  have hd' := P.at_ordinary h.feasible hj hd
  exact ⟨d', hd', P.ends, hb.in_supplement h.feasible
    ⟨j, hj, hd', C.calls_free h.feasible hb⟩⟩

include hinj in
theorem long_misses (ht : C.ExteriorOption f t)
    (hj : j ∈ books (F \ C.B)) (hd : d ∈ support j) (hz : z ∈ r) : ¬ OnGroup j z := by
  obtain ⟨_, _, hb, hh, P, _⟩ := A.long_pair h hinj U hl ht
  exact hb.ordinary_target h A.single A.first (.inl A.outer) hh hj
    (P.at_ordinary h.feasible hj hd) (.inr (.inr hz))

end Giant
end Tuza.ColorPlan
