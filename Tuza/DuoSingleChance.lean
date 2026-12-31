import Tuza.DuoSingleTips

/-! # A saving when the other contacts have at most three distinct tips -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


variable {α x y z w u v : V}


open Credits (bit halfPow)
open scoped Classical
namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include h A

theorem shared_tip (H : C.BasicKey s(v,x) t) (J : C.ExteriorOption s(u,x) t) :
    ∃ y, t = s(x,y) ∧ y ∈ C.soloTips u x ∧ y ∈ C.soloTips v x := by
  obtain ⟨p,d,hp,ht⟩ := J.triangle
  obtain ⟨_,q,hq,hu⟩ := H
  have ht' := ht
  have hu' := hu
  rw [eq_swap (a := u) (b := x)] at ht'
  rw [eq_swap (a := v) (b := x)] at hu'
  have hs : {tri x u v} ∈ F := by rw [tri_rotate]; exact A.single
  have huv := (tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))).1
  obtain ⟨y,rfl,rfl,rfl⟩ := two_red_sides hs J.1 ht' hu' huv
  exact ⟨y,rfl,mem_filter.mpr ⟨mem_univ _,_,hp.blue h.feasible,_,J.1,ht,by simp,by simp⟩,
    mem_filter.mpr ⟨mem_univ _,_,C.nonbase_blue hq,_,J.1,hu,by simp,by simp⟩⟩

theorem solo_chance {n : ℕ} (hy : y ∈ C.soloTips u x)
    (hc : ((C.soloTips u x ∪ C.soloTips v x).erase y).card ≤ n) :
    halfPow (n+3) ≤ mass (C.soloEvent u v x y) := by
  let L := (C.soloTips u x ∪ C.soloTips v x).erase y
  let M := L.filter fun z => s(x,z) ∈ extended G F
  let N := L.filter fun z => s(x,z) ∉ extended G F
  have hm : M.card + N.card = L.card := card_filter_add_card_filter_not
    (fun z => s(x,z) ∈ extended G F)
  obtain ⟨hv,hu,_⟩ := A.arms h
  have hf (z) (hz : z ∈ C.soloTips u x ∪ C.soloTips v x) :
      z ≠ u ∧ z ≠ v ∧ z ≠ x := by
    have hn : ¬ OnGroup {tri u v x} z := (mem_union.mp hz).elim
      (soloTips_off h A.single hu) (soloTips_off h A.single hv)
    exact ⟨fun he => hn ⟨_,by simpa using hu,by simp [he]⟩,
      fun he => hn ⟨_,by simpa using hv,by simp [he]⟩,
      fun he => hn ⟨_,by simpa using hu,by simp [he]⟩⟩
  have hh := hf y (mem_union_left _ hy)
  have hn := tri_distinct ((h.feasible.valid _ A.single).subset (mem_singleton_self _))
  apply Credits.Colors.align_bound (A := insert x (insert y M)) (B := insert u (insert v N))
  · exact insert_nonempty ..
  · apply disjoint_left.mpr
    intro z ha hb
    have h₁ : z ∈ M → z ≠ u ∧ z ≠ v ∧ z ≠ x := fun h => hf _ (mem_erase.mp (mem_filter.mp h).1).2
    have h₂ : z ∈ N → z ≠ y ∧ z ≠ x := fun h =>
      ⟨(mem_erase.mp (mem_filter.mp h).1).1,(hf _ (mem_erase.mp (mem_filter.mp h).1).2).2.2⟩
    have h₃ : z ∈ M → z ∈ N → False := fun h h' => (mem_filter.mp h').2 (mem_filter.mp h).2
    simp only [mem_insert] at ha hb
    grind only
  · change L.card ≤ n at hc
    have := card_insert_le x (insert y M)
    have := card_insert_le y M
    have := card_insert_le u (insert v N)
    have := card_insert_le v N
    omega
  rintro c ⟨b,h₁,h₂⟩
  simp only [forall_mem_insert] at h₁ h₂
  refine ⟨by simp [h₂.1,h₁.1],by simp [h₂.2.1,h₁.1],h₁.2.1.trans h₁.1.symm,?_⟩
  intro z hz hzy
  have hz' : z ∈ L := mem_erase.mpr ⟨hzy,hz⟩
  by_cases H : s(x,z) ∈ extended G F
  · exact iff_of_true ((h₁.2.2 z (mem_filter.mpr ⟨hz',H⟩)).trans h₁.1.symm) H
  exact iff_of_false (by simp [h₁.1,h₂.2.2 z (mem_filter.mpr ⟨hz',H⟩)]) H

omit A in
theorem solo_take (H : C.BasicKey s(v,x) s(x,y)) (J : C.ExteriorOption s(u,x) s(x,y))
    {c : V → Bool} (hE : C.soloEvent u v x y c) :
    longTake s(u,x) (C.outerTests s(u,x)) c ∧ longTake s(v,x) (C.outerTests s(v,x)) c := by
  have ht : Cut.same c s(x,y) = true := by simp [hE.2.2.1]
  obtain ⟨hr,p,hp,hp'⟩ := H
  have hv : Cut.same c s(v,x) = false := by simp [hE.2.1]
  refine ⟨J.taken h.feasible (by simp [hE.1]) ht, p,mem_filter.mpr
    ⟨C.nonbase_blue hp,_,hr,hp'⟩,hv,?_⟩
  obtain ⟨i,j,z,he,rfl,hr',_⟩ := named_contact hp' rfl
  rw [hr'] at ht
  rw [he] at hv
  simp at ht
  simpa [ht] using hv

end MultipleLengths
end
end Tuza.ColorPlan
