import Tuza.FanMoveFrame
import Tuza.WeightedGap

/-! # The heads purchase after any compatible set of fan changes -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {P Q : PageGroup (Sym2 V)} {S T : Finset (Sym2 V)}
    {a x y u v w z : V} {e f r g : Sym2 V}

variable {E R : Finset (Sym2 V)}
namespace ColorPlan

structure Moves (C : ColorPlan G F) (E R : Finset (Sym2 V)) : Prop where
  at_base : ∀ e ∈ E, ∃ S P r, r ∈ R ∧ C.FanMove S P e r ∧
    ∀ g ∈ E, e ≠ g → ∃ U Q t, t ∈ R ∧ C.FanMove U Q g t ∧ S ≠ U ∧ r ≠ t

namespace Moves
variable (M : C.Moves E R) (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
include M h

theorem sub : E ⊆ C.compulsory := by
  intro e he
  obtain ⟨_,_,_,_,J,_⟩ := M.at_base e he
  exact J.compulsory h

theorem separate : Disjoint (bases C.chooseAll.selected) E := by
  refine disjoint_right.mpr fun e he => ?_
  obtain ⟨_,_,_,_,J,_⟩ := M.at_base e he
  exact J.not_special_base h

include hi
theorem all_sub : bases C.chooseAll.selected ∪ E ⊆ C.compulsory :=
  union_subset ((C.chooseAll.specialBooks h hi).compulsory h.feasible) (M.sub h)

theorem safe (ht : T ∈ triangles G)
    (hd : ¬ Disjoint T C.compulsory) (he : ¬ T ⊆ extended G F ∪ R) :
    ¬ Disjoint T (C.compulsory \ (bases C.chooseAll.selected ∪ E)) := by
  obtain ⟨f,hft,hf⟩ := not_subset.mp he
  have hout : f ∉ extended G F := fun hm => hf (mem_union_left _ hm)
  have hm : ¬ T ⊆ extended G F := fun hs => hout (hs hft)
  have hh : ¬ Disjoint T (C.compulsory \ bases C.chooseAll.selected) := by
    by_cases hs : Disjoint T (bases C.chooseAll.selected)
    · obtain ⟨e,het,hec⟩ := not_disjoint_iff.mp hd
      exact not_disjoint_iff.mpr ⟨_,het,mem_sdiff.mpr ⟨hec,disjoint_left.mp hs het⟩⟩
    exact ((C.chooseAll.specialBooks h hi).full_extra h ht hs hm).2
  obtain ⟨e,het,hec⟩ := not_disjoint_iff.mp hh
  have heq0 : C.compulsory \ (bases C.chooseAll.selected ∪ E) =
      (C.compulsory \ bases C.chooseAll.selected) \ E := by
    ext i; simp only [mem_sdiff,mem_union]; tauto
  rw [heq0]
  by_cases heE : e ∈ E
  case neg => exact not_disjoint_iff.mpr ⟨_,het,mem_sdiff.mpr ⟨hec,heE⟩⟩
  have miss {x s P r} (hx : x ∈ T) (hr : r ∈ R) (W : C.FanMove s P x r) : r ∉ T :=
    fun ht' => he ((W.companion T ht hx ht').trans
      (insert_subset (mem_union_right _ hr) subset_union_left))
  obtain ⟨S,P,r,hr,J,hn⟩ := M.at_base e heE
  obtain ⟨g,hg,heq⟩ := J.other h hi ht het hft hout (miss het hr J)
  have hgt : g ∈ T := by simp [heq]
  refine not_disjoint_iff.mpr ⟨_,hgt,mem_sdiff.mpr ⟨hg,?_⟩⟩
  intro hgE
  have hne : e ≠ g := by
    intro he'
    have hh' := triangles_triple G _ ht
    rw [heq,he',insert_comm,insert_eq_of_mem (mem_singleton_self g)] at hh'
    have : ({f,g} : Finset _).card ≤ 2 := card_le_two
    omega
  obtain ⟨U,Q,t,htr,L,hs,hr'⟩ := hn g hgE hne
  exact J.toSwitch.second_switch h L.toSwitch ht heq hout (miss het hr J)
    (miss hgt htr L) hs hr'

end Moves
end ColorPlan
end Tuza
