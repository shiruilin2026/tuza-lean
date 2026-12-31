import Tuza.DuoRoutedPrice
import Tuza.DuoSingleChance

/-! # Simultaneously inactive tips outside a shared red at two short demands -/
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
open Tuza.Requests (act)
open scoped Classical
namespace ShortDuo
variable (A : C.ShortDuo (tri u v x) s(u,x) s(v,x) g r t)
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
  have hv := A.right
  have hu := A.left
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

theorem lean_discount (J : C.ExteriorOption s(u,x) t)
    (B : C.Primary s(v,x) p t)
    (he : (C.exteriorBases s(u,x)).card = 1) (hf : (C.exteriorBases s(v,x)).card = 1) :
    ∃ Z : (V → Bool) → Edges V, (∀ c, C.outerCovered s(u,x) c (Z c) ∧
      (act s(v,x) p c → C.outerCovered s(v,x) c (Z c))) ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 171/4 := by
  obtain ⟨y,rfl,h₁,h₂⟩ := A.shared_tip h A.second.basic J
  have ha := C.soloTips_card u x
  have hb := C.soloTips_card v x
  rw [A.count_first,he] at ha
  rw [A.swap.count_first,hf] at hb
  have hm := card_union_add_card_inter (C.soloTips u x) (C.soloTips v x)
  have hh := card_pos.mpr (show (C.soloTips u x ∩ C.soloTips v x).Nonempty from
    ⟨y,mem_inter.mpr ⟨h₁,h₂⟩⟩)
  have hs := A.solo_chance h (n := 2) h₁ (by
    rw [card_erase_of_mem (mem_union_left _ h₁)]
    omega)
  let E := C.soloEvent u v x y
  let Z := fun c => if E c then ({s(x,y)} : Edges V) else
    C.takeOuter s(u,x) c ∪ (if act s(v,x) p c then {s(v,x)} else ∅)
  refine ⟨Z,?_,?_⟩
  · intro c
    by_cases hE : E c
    · simp only [Z,hE,↓reduceIte]
      exact ⟨soloCovered hE.2.2.1 (fun z hz => hE.2.2.2 z (mem_union_left _ hz)),
        fun _ => soloCovered hE.2.2.1 (fun z hz => hE.2.2.2 z (mem_union_right _ hz))⟩
    simp only [Z,hE,↓reduceIte]
    refine ⟨C.outer_hit _ _ subset_union_left,?_⟩
    intro hp a _ r _ _ _
    exact not_disjoint_iff.mpr ⟨s(v,x),by simp,mem_union_right _ (by simp [hp])⟩
  have hcost : (𝔼 c, ((Z c).card : ℚ)) ≤ mass (longTake s(u,x) (C.outerTests s(u,x))) +
      mass (act s(v,x) p) - mass E := by
    unfold mass
    rw [← expect_add_distrib,← expect_sub_distrib]
    apply expect_le_expect
    intro c _
    by_cases hE : E c
    · have hu := (MultipleLengths.solo_take h A.second.basic J hE).1
      have hv : act s(v,x) p c := by
        have hv : Cut.same c s(v,x) = false := by simp [hE.2.1]
        have ht : Cut.same c s(x,y) = true := by simp [hE.2.2.1]
        obtain ⟨i,j,z,ha,hb,hc,_⟩ := named_contact B.triangle rfl
        rw [ha,hb]
        rw [hc] at ht
        rw [ha] at hv
        simp at ht
        exact ⟨hv,by simpa [ht] using hv⟩
      simp [Z,hE,hu,hv]
    simp only [Z,hE,↓reduceIte,Credits.bit_no (not_false),sub_zero,← outer_card]
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    by_cases hv : act s(v,x) p c <;> simp [hv]
  have hS := (h.feasible.valid _ A.single).subset (mem_singleton_self _)
  have hu := outerTests_rate (C := C) h.feasible (triangle_subset_edges G hS A.left)
    (n := 2) (by rw [A.count_first,he])
  rw [Requests.activation B.triangle] at hcost
  norm_num [halfPow] at hu hs
  unfold E at hcost
  linarith only [hcost,hu,hs]

end ShortDuo
end
end Tuza.ColorPlan
