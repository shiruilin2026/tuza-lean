import Tuza.WeakPartition
import Tuza.OrdinarySavings

/-! # The remaining fans with unique paired red (§§14, 22) -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
variable {U W Z R : Finset (Sym2 V)} {p q d t : Sym2 V}
    {X Y L M : Event V} {I : Type*} [Fintype I] [DecidableEq I]

def InSingle (F : GroupFamily (Sym2 V)) (e : Sym2 V) :=
  ∃ U : Finset (Sym2 V), {U} ∈ F ∧ e ∈ U

include h in
theorem FanLengths.partner_type (A : C.FanLengths a x y u) (hs : {tri a x y} ∈ F) :
    C.OrdinarySpoke s(x,u) ∨ InSingle F s(x,u) := by
  have hk := (C.fan_basic_keys h hs ((A.first_tip u).mpr rfl) ((A.second_tip u).mpr rfl)).1
  obtain ⟨p,B⟩ := hk.primary
  obtain ⟨rfl,_⟩ := B.label A.first
  have he : s(a,x) ∈ tri a x y := by simp [tri]
  rcases B.other h hs he with hn|⟨U,hU,hu,hT⟩
  · exact .inl hn
  refine .inr ⟨U,hU,?_⟩
  obtain ⟨b,hb,hbu⟩ := not_disjoint_iff.mp hT
  rw [mem_insert,mem_insert,mem_singleton] at hb
  rcases hb with rfl|rfl|rfl
  · exact False.elim (hu (singleton_injective (h.feasible.owner hU hs
      (by simpa using hbu) (by simpa using he))))
  · exact hbu
  exact False.elim (B.outer (mem_union_left _ (IsFeasible.single_sub hU hbu)))

structure UniqueFan (C : ColorPlan G F) (a x y u : V) : Prop where
  single : {tri a x y} ∈ F
  lengths : C.FanLengths a x y u
  unique : ∀ ⦃c d z v⦄, {tri c d z} ∈ F → C.FanLengths c d z v →
    s(a,u) = s(c,v) → tri a x y = tri c d z
  ordinary : tri a x y ∉ C.specialSingles
  noLatent : ∀ e ∈ tri a x y, ¬C.SafeLatent e
  noMove : ∀ P e r, ¬C.FanMove (tri a x y) P e r

namespace UniqueFan
variable (D : C.UniqueFan a x y u)
include D

theorem flip : C.UniqueFan a y x u := by
  have he := tri_swap_last a y x
  exact ⟨he.symm ▸ D.single,D.lengths.reverse,
    fun _ _ _ _ hs A hh => he.trans (D.unique hs A hh),by rw [he]; exact D.ordinary,
    by rw [he]; exact D.noLatent,by rw [he]; exact D.noMove⟩

theorem choice (hx : InSingle F s(x,u)) : C.FanChoice a x y u := by
  refine ⟨D.single,D.lengths,hx,?_⟩
  rintro ⟨P,hP,he⟩
  obtain ⟨U,hU,hu⟩ := hx
  exact D.ordinary (mem_specialSingles.mpr ⟨P,.inr ⟨hP,D.single,a,x,y,u,rfl,he,D.lengths,
    ⟨U,hU,.inl hu⟩,D.unique⟩⟩)

include h

theorem not_mixed (hx : InSingle F s(x,u)) (hy : C.OrdinarySpoke s(y,u)) : False :=
  D.noLatent s(a,x) (by simp [tri]) ((D.choice hx).mixed h hy)

theorem no_Y (hx : InSingle F s(x,u)) (hy : InSingle F s(y,u))
    {P Q : PageGroup (Sym2 V)} {d w : V}
    (B : C.SpokeFan w x u d P Q) (hp : P ≠ Q) : False :=
  D.noLatent s(a,y) (tip_edge _ _ _) ((D.flip.choice hy).by_neighbor h
    (D.choice hx).openEdge B hp)

include hi

theorem needed (hy : InSingle F s(y,u)) (hw : {tri x u w} ∈ F) :
    ¬C.Dispensable (tri x u w) (tri a x u) := fun hd =>
  D.noLatent s(a,y) (tip_edge _ _ _) ((D.flip.choice hy).by_guard h hi hw hd)

theorem cases_YZ :
    (∃ P Q, C.SpokeFan a x y u P Q ∧ P ≠ Q) ∨
    (InSingle F s(x,u) ∧ InSingle F s(y,u)) := by
  rcases D.lengths.partner_type h D.single with hx|hx <;>
    rcases D.flip.lengths.partner_type h D.flip.single with hy|hy
  · obtain ⟨P,Q,B⟩ := D.lengths.spoke_fan h D.single hx hy
    refine .inl ⟨P,Q,B,?_⟩
    rintro rfl
    obtain ⟨_,M⟩ := B.move h hi D.lengths
    exact D.noMove _ _ _ M
  · exact False.elim (D.flip.not_mixed h hy hx)
  · exact False.elim (D.not_mixed h hx hy)
  exact .inr ⟨hx,hy⟩

end UniqueFan
end
end Tuza.ColorPlan
