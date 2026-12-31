import Tuza.PairedChoice

/-! # Counting regular neighbors of the paired short demands (§13.3)

The middle possibility for an unused edge can be avoided in the
count. A single containing that edge also contains one of the two
outer edges, because it meets the long demand at a vertex.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T : Finset (Sym2 V)}
    {e f g : Sym2 V} {a x y u v w t p q r s : V} {P Q : PageGroup (Sym2 V)}

theorem along_bound (h : IsFeasible (triangles G) F)
    (hh : ∀ T ∈ C.regularAlong S e, f ∈ T ∨ g ∈ T) :
    (C.regularAlong S e).card ≤ 2 := by
  classical
  let X := C.regularAlong S e
  have hs {T} (ht : T ∈ X) : {T} ∈ F := by
    obtain ⟨_,_,_,_,W,_⟩ := (mem_regularAlong h).mp ht
    exact W.second
  have cap {Y : Finset (Finset (Sym2 V))} (hy : Y ⊆ X) (a : Sym2 V)
      (ha : ∀ T ∈ Y, a ∈ T) : Y.card ≤ 1 := by
    refine card_le_one.mpr fun T hT U hU => singleton_injective (h.owner (e := a)
      (hs (hy hT)) (hs (hy hU)) ?_ ?_)
    · simpa using ha T hT
    · simpa using ha U hU
  change X.card ≤ 2
  rw [← card_filter_add_card_filter_not (fun T => f ∈ T)]
  exact Nat.add_le_add
    (cap (filter_subset _ _) f (fun _ ht => (mem_filter.mp ht).2))
    (cap (filter_subset _ _) g (fun _ ht => (hh _ (mem_filter.mp ht).1).resolve_left
      (mem_filter.mp ht).2))

theorem Corners.extended_second (K : C.Corners P x p u r) : s(p,u) ∈ support P := by
  rw [K.shape]; simp [tri]

theorem Corners.base (K : C.Corners P x p u r) : s(x,p) ∈ support P := by
  rw [K.shape]; simp [tri]

theorem Corners.first_far (K : C.Corners P x p u r) : s(x,r) ∈ support P := by
  rw [K.shape]; simp [tri]

theorem Corners.second_far (K : C.Corners P x p u r) : s(p,r) ∈ support P := by
  rw [K.shape]; simp [tri]

namespace SpokeFan
variable (A : C.SpokeFan a x y u P Q) (h : IsOptimal (triangles G) F) (hpq : P ≠ Q)
include h

omit h [Fintype V] in
private theorem edge_ne {V : Type*} [DecidableEq V] {P Q : PageGroup (Sym2 V)}
    {x y z : V} (hd : Disjoint (support P) (support Q))
    (hx : s(x,y) ∈ support P) (hy : s(x,z) ∈ support Q) : y ≠ z :=
  fun hh => disjoint_left.mp hd hx (hh.symm ▸ hy)

theorem middle (ht : T ∈ C.regularAlong (tri a x y) s(x,y))
    (hxs : x ≠ s) (hyr : y ≠ r) (hrs : s(r,s) ∈ T) : s(x,s) ∈ T ∨ s(r,y) ∈ T := by
  obtain ⟨b,k,m,R,W,_⟩ := (mem_regularAlong h.feasible).mp ht
  have ht' := (h.feasible.valid _ W.second).subset (mem_singleton_self _)
  obtain ⟨c,hc,hb⟩ := common_vertex_in_triangle W.triad (by simp : s(x,y) ∈ _) (by simp : b ∈ _)
  rcases Sym2.mem_iff.mp hc with rfl|rfl
  · exact .inl (triangle_ends ht' W.right hrs hb (by simp) hxs)
  exact .inr (triangle_ends ht' hrs W.right (by simp) hb hyr.symm)

include A hpq

/-- When both bases contain u, the two choice edges meet at u. -/
theorem two_through (L : C.Corners P u p x r) (M : C.Corners Q u q y s) :
    (C.regularAlong (tri a x y) s(x,y)).card ≤ 2 := by
  refine along_bound (f := s(x,s)) (g := s(r,y)) h.feasible ?_
  intro T ht
  obtain ⟨v,w,t,hm,hv,hw,htx,hty,hxy⟩ := A.forced_pair h hpq ht
  have hl := L.options h.feasible (e := s(v,t)) (by rw [Sym2.eq_swap (a := u) (b := x)]; exact hv)
  have hr := M.options h.feasible (e := s(w,t)) (by rw [Sym2.eq_swap (a := u) (b := y)]; exact hw)
  have hsep := A.separate h hpq
  have h₁ := edge_ne hsep L.base M.base
  have h₂ := edge_ne hsep L.base M.first_far
  have h₃ := edge_ne hsep L.first_far M.base
  have h₄ := edge_ne hsep L.first_far M.first_far
  have hxs : x ≠ s := fun hh => A.flip.missing h hpq.symm (M.on_iff.mpr (by simp [hh]))
  have hyr : y ≠ r := fun hh => A.missing h hpq (L.on_iff.mpr (by simp [hh]))
  have hln := L.distinct
  have hrn := M.distinct
  simp at hln hrn
  have cases : s(v,w) = s(x,s) ∨ s(v,w) = s(r,y) ∨ s(v,w) = s(r,s) := by
    simp only [Sym2.eq_iff] at hl hr hxy ⊢
    grind (splits := 18) only
  rcases cases with he|he|he
  · exact .inl (he ▸ hm)
  · exact .inr (he ▸ hm)
  exact middle h ht hxs hyr (he ▸ hm)

/-- When neither base contains u, a common opposite tip yields the
same middle-edge argument. Otherwise at most two pairs can meet. -/
theorem two_away (L : C.Corners P x p u r) (M : C.Corners Q y q u s) :
    (C.regularAlong (tri a x y) s(x,y)).card ≤ 2 := by
  have hsep := A.separate h hpq
  have h₁ : p ≠ q := fun hh => disjoint_left.mp hsep L.extended_second (hh.symm ▸ M.extended_second)
  have hln := L.distinct
  have hrn := M.distinct
  simp at hln hrn
  by_cases hrs : r = s
  · subst s
    have hxq : x ≠ q := fun hh => A.flip.missing h hpq.symm (M.on_iff.mpr (by simp [hh]))
    have hyp : y ≠ p := fun hh => A.missing h hpq (L.on_iff.mpr (by simp [hh]))
    refine along_bound (f := s(x,q)) (g := s(p,y)) h.feasible ?_
    intro T ht
    obtain ⟨v,w,t,hm,hv,hw,htx,hty,hxy⟩ := A.forced_pair h hpq ht
    have hl := L.options h.feasible hv
    have hr := M.options h.feasible hw
    have cases : s(v,w) = s(x,q) ∨ s(v,w) = s(p,y) ∨ s(v,w) = s(p,q) := by
      simp only [Sym2.eq_iff] at hl hr hxy ⊢
      grind (splits := 18) only
    rcases cases with he|he|he
    · exact .inl (he ▸ hm)
    · exact .inr (he ▸ hm)
    exact middle h ht hxq hyp (he ▸ hm)
  by_cases hrq : r = q
  · have hps : p ≠ s := by
      rintro rfl
      apply disjoint_left.mp hsep L.second_far
      rw [Sym2.eq_swap,hrq]
      exact M.second_far
    refine along_bound (f := s(x,s)) (g := s(p,s)) h.feasible ?_
    intro T ht
    obtain ⟨v,w,t,hm,hv,hw,htx,hty,hxy⟩ := A.forced_pair h hpq ht
    have hl := L.options h.feasible hv
    have hr := M.options h.feasible hw
    have cases : s(v,w) = s(x,s) ∨ s(v,w) = s(p,s) := by
      simp only [Sym2.eq_iff] at hl hr hxy ⊢
      grind (splits := 18) only
    rcases cases with he|he <;> rw [he] at hm <;> first | exact Or.inl hm | exact Or.inr hm
  refine along_bound (f := s(r,y)) (g := s(r,q)) h.feasible ?_
  intro T ht
  obtain ⟨v,w,t,hm,hv,hw,htx,hty,hxy⟩ := A.forced_pair h hpq ht
  have hl := L.options h.feasible hv
  have hr := M.options h.feasible hw
  have cases : s(v,w) = s(r,y) ∨ s(v,w) = s(r,q) := by
    simp only [Sym2.eq_iff] at hl hr hxy ⊢
    grind (splits := 18) only
  rcases cases with he|he <;> rw [he] at hm <;> first | exact Or.inl hm | exact Or.inr hm


/-- The mixed orientation. When the second tips coincide, the
middle edge pq can use x but cannot use y, because yq is a spoke. -/
theorem two_mixed (L : C.Corners P x p u r) (M : C.Corners Q u q y s) :
    (C.regularAlong (tri a x y) s(x,y)).card ≤ 2 := by
  have hsep := A.separate h hpq
  have h₁ : p ≠ q := fun hh => disjoint_left.mp hsep L.extended_second
    (by rw [hh,Sym2.eq_swap]; exact M.base)
  have h₂ : p ≠ s := fun hh => disjoint_left.mp hsep L.extended_second
    (by rw [hh,Sym2.eq_swap]; exact M.first_far)
  have hln := L.distinct
  have hrn := M.distinct
  simp at hln hrn
  by_cases hrs : r = s
  · subst s
    have hxq : x ≠ q := fun hh => A.flip.missing h hpq.symm (M.on_iff.mpr (by simp [hh]))
    refine along_bound (f := s(x,r)) (g := s(x,q)) h.feasible ?_
    intro T ht
    obtain ⟨v,w,t,hm,hv,hw,htx,hty,hxy⟩ := A.forced_pair h hpq ht
    have hl := L.options h.feasible hv
    have hr := M.options h.feasible (e := s(w,t)) (by rw [Sym2.eq_swap (a := u) (b := y)]; exact hw)
    have hwu : w ≠ u := by
      obtain ⟨_,_,_,_,W,hk,_⟩ := (mem_regularAlong h.feasible).mp ht
      have J : C.FanJoin a x y u P Q T _ _ := ⟨A,W.second,W.right,hk,W.triad⟩
      exact fun hh => J.paired_far h.feasible hm u (by simp) (by simp [hh])
    have cases : s(v,w) = s(x,r) ∨ s(v,w) = s(x,q) ∨ s(v,w) = s(p,q) := by
      simp only [Sym2.eq_iff] at hl hr hxy ⊢
      grind (splits := 18) only
    rcases cases with he|he|he
    · exact .inl (he ▸ hm)
    · exact .inr (he ▸ hm)
    have hyq : y ≠ q := by grind only
    have hpq' : s(q,p) ∈ T := by rw [Sym2.eq_swap]; exact he ▸ hm
    have hyp : y ≠ p := fun hh => A.missing h hpq (L.on_iff.mpr (by simp [hh]))
    rcases middle h ht hxq hyp (he ▸ hm) with hh|hh
    · exact .inr hh
    have hT := (mem_regularAlong h.feasible).mp ht
    obtain ⟨_,_,_,_,W,_⟩ := hT
    have hqy := triangle_ends ((h.feasible.valid _ W.second).subset (mem_singleton_self _))
      hpq' hh (by simp : q ∈ _) (by simp : y ∈ _) hyq.symm
    exact False.elim ((M.ordinary h.feasible (show Rib u q y r q y from by simp [Rib])).off_ordinary_core
      (mem_biUnion.mpr ⟨_,C.single_ordinary W.second,by simpa using hqy⟩))
  refine along_bound (f := s(x,s)) (g := s(p,s)) h.feasible ?_
  intro T ht
  obtain ⟨v,w,t,hm,hv,hw,htx,hty,hxy⟩ := A.forced_pair h hpq ht
  have hl := L.options h.feasible hv
  have hr := M.options h.feasible (e := s(w,t)) (by rw [Sym2.eq_swap (a := u) (b := y)]; exact hw)
  have cases : s(v,w) = s(x,s) ∨ s(v,w) = s(p,s) := by
    simp only [Sym2.eq_iff] at hl hr hxy ⊢
    grind (splits := 18) only
  rcases cases with he|he <;> rw [he] at hm <;> first | exact Or.inl hm | exact Or.inr hm

/-- Lemma 13.3 for the actual set of neighboring regular singles. -/
theorem two_regular : (C.regularAlong (tri a x y) s(x,y)).card ≤ 2 := by
  rcases corners_at_spoke h.feasible A.first A.left A.offLeft with ⟨p,r,L⟩|⟨p,r,L⟩ <;>
    rcases corners_at_spoke h.feasible A.second A.right A.offRight with ⟨q,s,M⟩|⟨q,s,M⟩
  · exact A.two_away h hpq L M
  · exact A.two_mixed h hpq L M
  · rw [tri_swap_last,Sym2.eq_swap]
    exact A.flip.two_mixed h hpq.symm M L
  exact A.two_through h hpq L M

end SpokeFan
end Tuza.ColorPlan
