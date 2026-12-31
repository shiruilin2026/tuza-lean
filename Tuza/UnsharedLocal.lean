import Tuza.UnsharedGain

/-! # An 86-unit bill with all regular neighbors and all the §15 slots -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable {a b m d p l q : Sym2 V} {j' : PageGroup (Sym2 V)}
    {R : Finset (Edges V)} (Q : X.Orders)

private theorem small_charge {n k : ℕ} (hn : n ≤ 2) (hk : n + k ≤ 4) :
    23/2 + (4:ℚ) * k ≤ 36 * halfPow 0 * (3/4)^n := by
  have ht : ∀ n : Fin 3, ∀ k : Fin 5, n.val+k.val ≤ 4 →
      23/2 + (4:ℚ) * k.val ≤ 36 * halfPow 0 * (3/4)^n.val := by decide +kernel
  exact ht ⟨n,by omega⟩ ⟨k,by omega⟩ hk

private theorem saved_charge {n k e : ℕ} (hn : (n = 3 ∧ k ≤ 1 ∧ e = 0) ∨
    (n ≤ 1 ∧ n + k ≤ 2 ∧ e = 1)) : savedPrice n e + 4 * k ≤ 49/2 := by
  have ht : ∀ n : Fin 4, ∀ k : Fin 3, ∀ e : Fin 2,
      (n.val = 3 ∧ k.val ≤ 1 ∧ e.val = 0) ∨ (n.val ≤ 1 ∧ n.val + k.val ≤ 2 ∧ e.val = 1) →
      savedPrice n.val e.val + 4 * k.val ≤ 49/2 := by decide +kernel
  exact ht ⟨n,by omega⟩ ⟨k,by omega⟩ ⟨e,by omega⟩ hn

include h hi

theorem local_short (hf : f ∈ X.entry i) (hu : X.GiantLong i f)
    (H : X.LocalDuty D L i f r t) (he : C.exteriorBases f = ∅)
    (hn : (X.splitsLong D i f).card ≤ 2)
    (hk : (X.splitsLong D i f).card + (X.enabledOrders P i f).card ≤ 4) :
    X.MarkClaim K P D L i 86 := by
  let Q := X.headOrders (X.entry i) f (X.outerNeighbors (X.entry i) f) h.feasible
  have hz : halfPow 0 ≤ X.retained D L Q i f true := by
    refine X.retained_floor D L Q fun w => ?_
    simpa [he] using card_le_card (X.fixed_at_head h D L hf H w)
  have hh := X.long_floor D L Q (le_refl (X.splitsLong D i f).card) hz
    (X.retained_nonneg D L Q i f false)
    (by simpa using mul_nonneg (show (0:ℚ) ≤ 36 by decide) (Credits.halfPow_nonneg 0))
  simp only [mul_zero,add_zero] at hh
  have hq := (Rat.cast_le (K := ℝ)).mpr ((small_charge hn hk).trans hh)
  push_cast at hq
  refine X.adaptive_giant h hi K P D L Q hu ?_
  exact (add_le_add le_rfl (X.regular_price h hi P i f)).trans hq

theorem local_86 (A : C.Giant (X.entry i) f g m a r j')
    (J : C.SideBase (X.entry i) f p b d t) (ho : t ∉ extended G F)
    (hl : (p = g ∧ C.fullTriangles m = ∅ ∧ C.fullTriangles g = {{g,a,r},{g,b,t}}) ∨
      (p = m ∧ t = r ∧ C.fullTriangles m = {{m,b,r}} ∧ C.fullTriangles g = {{g,a,r}} ∧
        C.exteriorBases f = ∅))
    (H : X.LocalDuty D L i f r t) :
    X.MarkClaim K P D L i 86 := by
  obtain ⟨hn,hk,hx⟩ := X.enabled_split h hi P D A J ho H.1
  by_cases hE : (C.exteriorBases f).Nonempty
  · obtain ⟨hn',hk'⟩ := hx hE
    have hu := le_antisymm (A.long_options h) (card_pos.mpr hE)
    obtain ⟨hpg,he,hg⟩ := hl.resolve_right (fun h => by simp [h.2.2.2.2] at hE)
    subst p
    have hZ : 0 < (C.exteriorOptions f).card := by
      rw [card_exteriorOptions A.single A.first,hu];decide
    obtain ⟨k,hh⟩ := card_pos.mp hZ
    have hk := mem_exteriorOptions.mp hh
    have hn := A.long_ne h J ho hk
    have heq := A.long_class h hk
    subst k
    obtain ⟨q,l,hq,ht⟩ := hk.triangle
    have hT := mem_exteriorBases.mpr ⟨C.mem_baseTriangles.mpr
      ⟨ht,_,_,_,hq,.inl A.outer,rfl⟩,r,by simp,A.outer⟩
    have hs := eq_singleton_iff_unique_mem.mpr
      ⟨hT,fun _ hm => card_le_one.mp hu.le _ hm _ hT⟩
    exact X.saved_claim h hi K P D L A J ho he hg H hn (empty_subset _)
      (by rw [union_empty,hs]) (by rw [card_empty,add_zero,hu]) (hq.blue h.feasible) ht
      (saved_charge (.inr ⟨hn',hk',hu⟩))
  have he' := not_nonempty_iff_eq_empty.mp hE
  by_cases h3 : (X.splitsLong D i f).card = 3
  · obtain ⟨ht,q,hq,Hq⟩ := X.split_three h hi D A J ho H.1 h3
    obtain ⟨hpg,he,hg⟩ := hl.resolve_right (fun hu => ht hu.2.1.symm)
    subst p
    obtain ⟨_,_,_,l,k,Y,hh⟩ := X.split_opponent h D A hq
    have hm : q ∈ ({f,l,k} : Edges V) := by rw [←hh];simp
    rw [mem_insert,mem_insert,mem_singleton] at hm
    have hb : q ∈ C.blue := by
      rcases hm with rfl|rfl|rfl
      · exact C.single_edge_blue h.feasible A.single A.first
      · exact C.single_edge_blue h.feasible Y.right Y.second
      have hr : r ∈ ({f,l,q} : Edges V) := by rw [←hh];simp
      rw [mem_insert,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      · exact False.elim (A.outer (mem_union_left _ (IsFeasible.single_sub A.single A.first)))
      · exact False.elim (A.outer (mem_union_left _ (IsFeasible.single_sub Y.right Y.second)))
      rw [insert_eq_of_mem (mem_singleton_self _)] at Hq
      have hz := triangles_triple G _ Hq
      have hh := card_le_two (a := f) (b := r)
      omega
    exact X.saved_claim h hi K P D L A J ho he hg H ht.symm
      (singleton_subset_iff.mpr hq) (by rw [he',empty_union]) (by simp [he']) hb Hq
      (saved_charge (.inl ⟨h3,by omega,by simp [he']⟩))
  refine X.local_short h hi K P D L A.first ?_ H he' (by omega) hk
  refine ⟨_,_,_,_,_,_,_,_,_,A,J,ho,hl.imp (fun h => h.1) (fun h => ⟨h.1,h.2.1⟩),?_⟩
  intro e hu hne T ht
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hu
  rcases hl with ⟨hpg,he,hg⟩|⟨hpm,htr,hm,hg,_⟩
  · subst p
    rcases hu.resolve_left hne with rfl|rfl
    · simpa only [hg,mem_insert,mem_singleton] using ht
    exact False.elim (notMem_empty _ (he ▸ ht))
  subst p t
  rcases hu.resolve_left hne with rfl|rfl
  · exact .inl (mem_singleton.mp (hg ▸ ht))
  exact .inr (mem_singleton.mp (hm ▸ ht))

end
end Tuza.ColorPlan.RegularIndex
