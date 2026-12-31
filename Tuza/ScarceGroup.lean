import Tuza.ScarceFan
import Tuza.TeamBudget

/-! # One payment for scarce singles and short spokes -/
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

variable (K : C.BlockKit) {D U : Finset (Edges V)} {p : ℝ}

include h hi

theorem scarce_group (L : C.KLabels D) (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z) :
    X.Team K P (C.scarceSites ∪ D) (fun S e f r => C.FanPriority S e ∨ shortLaw C S e f r)
      (86 * C.scarceSites.card + 14 * C.release.card + 86 * D.card) := by
  obtain ⟨Y⟩ := C.scarceTable h hi
  obtain ⟨M⟩ := L.group_exists
  obtain ⟨A,B,Q,_,hp,hh,ht,ρ,hk⟩ := Y.joint h hi L M ∅ X P hd Y.freeTests K Y.free_subset
  refine ⟨fun b σ c => A b σ c ∪ B b σ c,Q,?_,?_⟩
  · have hm := (Rat.cast_le (K := ℝ)).mpr (MarkBuy.union_bound (C := C) A B)
    rw [Rat.cast_add] at hm
    rw [Y.free_zero,add_zero] at hp
    have he : (∑ T ∈ D, L.budget ∅ T) = 86 * D.card := by simp [KLabels.budget,mul_comm]
    rw [he] at hp
    exact (add_le_add hm le_rfl).trans hp
  intro b σ c S hs T e k I hd' hn hdis
  rcases mem_union.mp hs with hs|hs
  · let i : C.scarceSites := ⟨S,hs⟩
    cases b
    · exact False.elim (hd' (ht σ c i T e k I hn hdis).1)
    obtain ⟨he,hkey,U,f,hu,J,rfl,hnd,hq⟩ := hh σ c i T e k I hn hdis
    subst e
    exact ⟨rfl,U,f,k,J,rfl,.inl (Y.omitted_priority h i J hkey),hu,hnd,hq⟩
  obtain ⟨hr,hq⟩ := hk b σ c S hs T e k I hn (hdis.mono_right subset_union_right)
  obtain ⟨_,he,hb,⟨m,j,E,_⟩,hnot,U,f,r,J,hT⟩ := id hr
  subst T b e
  have hh' : shortLaw C S (L.long S) f r := ⟨_,_,_,_,_,E,hnot⟩
  refine ⟨rfl,U,f,r,J,rfl,.inr hh',?_,short_required h hi J hh',?_⟩
  · intro hu
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨_,_,V',p,hout,J',heq,_⟩ :=
        hh σ c ⟨U,hu⟩ _ _ _ (partner J h.feasible) hn hdis
      have he := (reverse_edges J J' heq h).1
      have hS : S = V' := by
        have h' : (L.long S) ∈ V' := he ▸ J'.second
        by_contra hn'
        have hd := h.feasible.disjoint J.left J'.right (by simpa using hn')
        simp only [Function.onFun,support_singleton] at hd
        exact disjoint_left.mp hd J.first h'
      exact hout (mem_union_right _ (hS ▸ hs))
    have hu' := (hk true σ c U hu _ _ _ (partner J h.feasible) hn
      (hdis.mono_right subset_union_right)).1
    exact L.no_conflict h M _ hr hu' J
  intro z hz
  subst U
  exact hq z f r J rfl

end
end Tuza.ColorPlan.RegularIndex
