import Tuza.DuoSelected
import Tuza.DuoSharedClaim

/-! # Opposite certificates at a common old red -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace ShortDuo
variable (A : C.ShortDuo S e f g r r)
include h hi A

theorem third_guard (W : C.CommonContact S T e p t)
    (ht : t ∉ extended G F) (hd : C.Dispensable T {e,p,t}) :
    (C.exteriorOptions g).card ≤ 1 := by
  obtain rfl := A.first.iff.mp (W.join ht |>.basic h.feasible)
  apply card_le_one.mpr
  intro a ha b hb
  have H := mem_exteriorOptions.mp ha
  have J := mem_exteriorOptions.mp hb
  obtain ⟨_,_,U⟩ := H.side A.third A.eg.symm
  obtain ⟨_,_,R⟩ := J.side A.third A.eg.symm
  have L := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := L.shape h.feasible
  rw [←book_sides] at hd
  obtain ⟨_,_,_,_,_,_,M⟩ := GuardLink.certificate L h hi hd
  apply M.unique h hi L hn U R H.1 J.1
  rintro rfl
  have hf := A.right
  rw [book_sides,mem_insert,mem_insert,mem_singleton] at hf
  obtain rfl := (hf.resolve_left A.ef.symm).resolve_right A.fg
  obtain ⟨_,_,_,hu⟩ := A.second.basic
  obtain ⟨z,hz,hz'⟩ := common_vertex_in_triangle hu (by simp : s(u,x) ∈ _) (by simp : s(v,w) ∈ _)
  rw [Sym2.mem_iff] at hz hz'
  simp at hn
  grind only

theorem guard_first (W : C.CommonContact S T e p t) (ht : t ∉ extended G F)
    (H : C.ExteriorOption g k)
    (hc : 2 ≤ (C.exteriorOptions g).card ∨ 2 ≤ (C.exteriorOptions e).card ∨
      1 ≤ (C.exteriorOptions f).card) : ¬ C.Dispensable T {e,p,t} := by
  intro hd
  rcases hc with hc|hc|hc
  · exact (not_lt_of_ge (A.third_guard h hi W ht hd)) hc
  · have he := hc.trans (card_le_card (option_subset C e))
    rw [C.card_baseKeys h A.single A.left] at he
    have hu := W.guard_multiple h hi ht hd A.third A.eg.symm he
    have hm := mem_exteriorOptions.mpr H
    have hh := card_exteriorOptions A.single A.third (C := C)
    rw [hu,card_empty] at hh
    exact notMem_empty _ (card_eq_zero.mp hh ▸ hm)
  obtain rfl := A.first.iff.mp (W.join ht |>.basic h.feasible)
  rw [card_exteriorOptions A.single A.right,W.guard_shared h hi ht hd A.right A.ef.symm
    A.second.basic (A.swap.other_empty h.feasible),card_empty] at hc
  omega

end ShortDuo

namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

include h

theorem duo_opposite_basic (I : C.Incidence (X.entry i) T e k) (J : X.BasicOpposite i T j) :
    T ∈ C.basicTriangles e ∧ X.FacingDisp i T := by
  obtain ⟨hj,hji,hd,f,t,B,H⟩ := J
  refine ⟨?_,j,hj,hji,X.incident_meets B,hd⟩
  obtain ⟨ht,p,_,r,hr,rfl⟩ := C.mem_basicTriangles.mp (B.basic H)
  have hm := I.demand_mem
  rw [mem_insert,mem_insert,mem_singleton] at hm
  have he := I.2.2.1
  have hef : e ≠ f := fun hh => hji (X.away h B.2.2.1 (hh ▸ he))
  have her : e ≠ r := ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub (X.entry_single i) he)) hr
  obtain rfl := (hm.resolve_left hef).resolve_right her
  exact C.mem_basicTriangles.mpr ⟨ht,f,C.single_nonbase h.feasible (X.entry_single j) B.2.2.1,
    r,hr,insert_comm _ _ _⟩

include hi in
theorem duo_guard_both (A : C.ShortDuo (X.entry i) e f g r r) (H : C.ExteriorOption g k)
    (hc : 2 ≤ (C.exteriorOptions g).card ∨ 2 ≤ (C.exteriorOptions e).card ∨
      2 ≤ (C.exteriorOptions f).card) : X.ScarceOpposite i := by
  intro T a t I hd j J
  obtain ⟨ht,hf⟩ := X.duo_opposite_basic h I J
  have hm := I.2.2.1
  rw [A.different_face h,mem_insert,mem_insert,mem_singleton] at hm
  exfalso
  suffices X.Near ∅ i T by simp [Near] at this
  rcases hm with rfl|rfl|rfl
  · have ha := X.basic_guarded h (i := i) rfl A.left
      (fun _ _ _ W hu => A.guard_first h hi W hu H (by omega))
    exact ha T ht I hd hf
  · have ha := X.basic_guarded h (i := i) rfl A.right
      (fun _ _ _ W hu => A.swap.guard_first h hi W hu H (by omega))
    exact ha T ht I hd hf
  exact False.elim (notMem_empty _ (A.gap ▸ ht))

end RegularIndex
end
end Tuza.ColorPlan
