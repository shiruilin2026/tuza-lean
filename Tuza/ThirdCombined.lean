import Tuza.ThirdSharedPlan

/-! # End-to-end marked receipts for the two-contact third-demand cases -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {o u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

open FullCut
variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
  {U : Bool → Edges V → Prop} {P Q : ℚ} {N M : ℕ}


namespace ThirdGrowth
variable (A : C.ThirdGrowth S f g m r) (H : C.SideBase S f m a d r)
    (J : C.SideBase S f g b l t)
open BlockKit.OfferedPart

include h in
theorem marked_part (K : C.BlockKit) (S : Edges V) :
    K.OfferedPart (fun coin T => coin = true ∧ ∃ e k, C.Incidence S T e k ∧ k ∈ extended G F) 0 0 := by
  refine ⟨fun _ _ _ => ∅,by simp [markBill],fun _ => .const _,?_⟩
  rintro _ σ c T hu _ ⟨rfl,e,k,I,hk⟩
  exact hu (history h I hk)

include A h H J hinj
theorem shared_mark_plan (K : C.BlockKit) (hm : t ∈ extended G F) :
    K.DuoPlan S (fun _ _ => False) 0 := by
  obtain ⟨q,hq⟩ := C.tag_of_red J.red
  have hq' : q ∈ extended G F := by
    by_contra he
    exact he ((C.exterior_tag hq he) ▸ hm)
  have hf := C.single_edge_blue h.feasible A.single A.first
  have hg := C.single_edge_blue h.feasible A.single A.second
  have he := h.feasible.occupied_edges (IsFeasible.single_sub A.single A.first)
  have Y := ((blue_tail (K := K) hf he).pair (tails J.triangle hg (J.call.blue h.feasible))).pair
    (marked_part h K S)
  refine A.shared_cost h hinj H J Y ?_ ?_ (by norm_num) (by decide)
  · intro T k I hd coin
    cases coin
    · obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := I
      exact .inl (.inl ⟨rfl,by simp⟩)
    obtain rfl := A.retained_match h hinj H J I hd hq
    exact .inr ⟨rfl,_,_,I,hq'⟩
  rintro (_|_)
  · exact .inl (.inr ⟨rfl,rfl⟩)
  exact .inr ⟨rfl,_,_,J.at_single h.feasible A.single hq,hq'⟩

theorem shared_plan (K : C.BlockKit) : K.DuoPlan S (fun _ _ => False) 0 := by
  by_cases ht : t ∈ extended G F
  · exact A.shared_mark_plan h hinj H J K ht
  exact A.shared_outside_plan h hinj H J K ht

omit H J in
theorem third_plan (K : C.BlockKit) (H : C.SideBase S f m a d s) (ho : s ∉ extended G F) :
    K.DuoPlan S (fun _ _ => False) 0 ∨
      (s = r ∧ C.fullTriangles g ⊆ C.basicTriangles g) := by
  by_cases he : s = r
  · subst s
    by_cases hh : C.fullTriangles g ⊆ C.basicTriangles g
    · exact .inr ⟨rfl,hh⟩
    obtain ⟨T,hT,hT'⟩ := not_subset.mp hh
    obtain ⟨b,l,t,J,_⟩ := A.actual_short (mem_sdiff.mpr ⟨hT,hT'⟩)
    exact .inl (A.shared_plan h hinj H J K)
  exact .inl (A.different_plan h hinj H ho he K)

end ThirdGrowth

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V))
    (L : JointDraw V → GroupLaw V) {i : Fin (singleCount F)}

include h hinj in
theorem third_bill (A : C.ThirdGrowth (X.entry i) f g m r)
    (H : C.SideBase (X.entry i) f m a d s) (ho : s ∉ extended G F) :
    X.MarkPageBill K P D L i 86 ∨
      (s = r ∧ C.fullTriangles g ⊆ C.basicTriangles g) := by
  rcases A.third_plan h hinj K H ho with H'|H'
  · exact .inl (X.finish_duo K P D L H' (by simpa using X.empty_bill K P D L i))
  exact .inr H'

end RegularIndex
end
end Tuza.ColorPlan
