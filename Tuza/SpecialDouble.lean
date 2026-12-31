import Tuza.SpecialTwin

/-! # Performing both special rotations -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H A : GroupFamily (Sym2 V)} {C : ColorPlan G F} {P Q : PageGroup (Sym2 V)}
    {x y z u v w a b j l m t q n o : V} {r s k : Sym2 V}

structure DoubleShift (G : SimpleGraph V) (H A : GroupFamily (Sym2 V))
    (P Q : PageGroup (Sym2 V)) (u v w x y z a b j : V) : Prop where
  feasible : IsFeasible (triangles G) A
  score_eq : score A + 6 = score H
  count : A.card + 2 = H.card
  support : occupied A ⊆ occupied H
  core_sub : core A ⊆ core H
  bases_sub : bases A ⊆ insert s(x,y) (insert s(a,b) (bases H))
  keeps : ∀ i ∈ books H, i ≠ P → i ≠ Q → i ∈ A
  free : Disjoint (tri u v w) (occupied A)
  left : ∀ l, l = x ∨ l = y → s(l,z) ∉ occupied A
  right : ∀ m, m = a ∨ m = b → s(m,j) ∉ occupied A

theorem DoubleShift.flip (M : DoubleShift G H A P Q u v w x y z a b j) :
    DoubleShift G H A Q P w v u a b j x y z := by
  refine ⟨M.feasible,M.score_eq,M.count,M.support,M.core_sub,?_,
    fun i hi hiq hip => M.keeps i hi hip hiq,?_,M.right,M.left⟩
  · rw [insert_comm]; exact M.bases_sub
  · rw [tri_rotate,tri_swap]; exact M.free

theorem DoubleShift.swap (M : DoubleShift G H A P Q u v w x y z a b j) :
    DoubleShift G H A P Q u v w y x z a b j := by
  refine ⟨M.feasible,M.score_eq,M.count,M.support,M.core_sub,?_,M.keeps,M.free,
    fun l hl => M.left _ hl.symm,M.right⟩
  rw [Sym2.eq_swap]; exact M.bases_sub

namespace Twin
variable (D : C.Twin P Q u v w x y z a b j)
include D

theorem rotate (h : IsFeasible (triangles G) F) (ho : IsFeasible (triangles G) H)
    (hsub : F \ C.B ⊆ H) (hback : occupied H ⊆ extended G F) :
    ∃ A, DoubleShift G H A P Q u v w x y z a b j := by
  have hs := hsub (C.single_ordinary D.left.single)
  have ht := hsub (C.single_ordinary D.right.single)
  have hp := (mem_filter.mp D.left.book).2
  obtain ⟨hq,hqc⟩ := mem_filter.mp D.right.book
  obtain ⟨B,L⟩ := D.left.toClosingSite.rotate ho hsub
  have ht' := L.keeps _ ht (by rintro rfl; simp at hp) (by simpa using D.diff.symm)
  have hq' := L.keeps _ (hsub hq) (D.books_ne h).symm (by rintro rfl; simp at hqc)
  obtain ⟨A,R⟩ := L.feasible.shift_special ht' (mem_filter.mpr ⟨hq',hqc⟩)
    (by simp [tri]) D.right.closing
  refine ⟨_,⟨R.feasible,?_,?_,R.support.trans L.support,R.core_sub.trans L.core_sub,?_,?_,?_,?_,?_⟩⟩
  · have := R.score_eq
    have := L.score_eq
    omega
  · have := R.count
    have := L.count
    omega
  · rw [insert_comm]
    exact R.bases_sub.trans (insert_subset_insert _ L.bases_sub)
  · intro i hi hip hiq
    obtain ⟨hi,hic⟩ := mem_filter.mp hi
    exact R.keeps _ (L.keeps _ hi hip (by rintro rfl; simp at hic)) hiq
      (by rintro rfl; simp at hic)
  · rw [book_sides,disjoint_insert_left,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun hm => D.left.clear_base L (R.support hm),
      fun hm => D.left.clear_exterior hback L (R.support hm),
      by rw [Sym2.eq_swap]; exact D.right.clear_base R⟩
  · intro l hl hm
    have hd := tri_distinct ((ho.valid _ hs).subset (mem_singleton_self _))
    refine L.demands _ ?_ ?_ (R.support hm)
    · rw [book_sides]; rcases hl with rfl|rfl <;> simp
    · simp only [Ne,Sym2.eq_iff]; grind only
  · intro l hl
    have hd := tri_distinct ((ho.valid _ ht).subset (mem_singleton_self _))
    refine R.demands _ ?_ ?_
    · rw [book_sides]; rcases hl with rfl|rfl <;> simp
    · simp only [Ne,Sym2.eq_iff]; grind only

theorem paid (h : IsOptimal (triangles G) F) (ho : IsFeasible (triangles G) H)
    (hsub : F \ C.B ⊆ H) (M : DoubleShift G H A P Q u v w x y z a b j)
    (W : C.Pick u w x y z l t r) (hr : r ∉ occupied H) :
    Disjoint (tri l z t) (occupied A) ∨ HasPartner A (tri l z t) := by
  have hw : C.FreedTip H l z t := ⟨_,W.witness,hr⟩
  refine hw.after_turn M.feasible M.support ?_ (M.left _ W.side)
  have hl := W.side
  have he : s(l,z) ∈ tri x y z := by rw [book_sides]; rcases hl with rfl|rfl <;> simp
  have ht := W.witness.off h.feasible D.left.single he
  have hd := tri_distinct ((h.feasible.valid _ D.left.single).subset (mem_singleton_self _))
  intro f hf hft hb
  have hn : f ≠ s(x,y) := by
    rintro rfl
    simp only [Off] at ht
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at hft
    grind only
  have hn' : f ≠ s(a,b) := fun heq => D.miss_closing h hl W.witness (heq ▸ hft)
  exact C.retain_nonbase ho hsub (Subset.refl _) hf
    ((mem_insert.mp ((mem_insert.mp (M.bases_sub hb)).resolve_left hn)).resolve_left hn')

/-- Three disjoint witnesses after the two rotations. -/
theorem three (h : IsOptimal (triangles G) F)
    (X : C.Pick u w x y z x t r) (Y : C.Pick u w x y z y q s)
    (Z : C.Pick w u a b j m n k)
    (htq : t ≠ q) (hxz : Disjoint (tri x z t) (tri m j n))
    (hyz : Disjoint (tri y z q) (tri m j n))
    (hrs : C.Separate r s) (hrk : C.Separate r k) (hsk : C.Separate s k) : False := by
  have hz (i) (hi : i ∈ C.B) : (({r,s,k} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have h₁ := hrs i hi
    have h₂ := hrk i hi
    have h₃ := hsk i hi
    refine card_le_one.mpr fun e he f hf => ?_
    simp only [mem_inter,mem_insert,mem_singleton] at he hf
    grind only
  obtain ⟨H,ho,hsub,hback,hfree⟩ := C.expose_sparse h hz
  obtain ⟨A,M⟩ := D.rotate h.feasible ho.feasible hsub hback
  have out (f : Sym2 V) (hf : f ∈ ({r,s,k} : Finset _)) (ht : ∃ l, C.Tag f l) :
      f ∉ occupied H := by
    obtain ⟨l,hl⟩ := ht
    exact hfree _ hf (C.tag_out h.feasible hl)
  have hd := X.witness.separate_demands Y.witness h.feasible D.left.single htq
  let W := ({tri x z t,tri y z q,tri m j n} : Finset _)
  have hW : IsPacking (triangles G) W := by
    refine IsPacking.insert ?_ X.witness.triangle (by simp [hd,hxz])
    refine IsPacking.insert ?_ Y.witness.triangle (by simpa using hyz)
    exact (empty_packing _).insert Z.witness.triangle (by simp)
  have neq {a b c d e f : V} (hd : Disjoint (tri a b c) (tri d e f)) :
      tri a b c ≠ tri d e f := fun heq =>
    disjoint_left.mp hd (tip_edge _ _ _) (heq ▸ tip_edge _ _ _)
  have hW3 : W.card = 3 := by simp [W,neq hd,neq hxz,neq hyz]
  have hT := (empty_packing _).insert D.left.triangle (by simp)
  refine ho.gain_after_change (triangles_triple G) M.feasible hT hW ?_
    (by simpa using M.free) ?_ ?_ (.inl (by simp; have := M.count; omega))
  · have hd₁ := D.misses h.feasible X
    have hd₂ := D.misses h.feasible Y
    have hd₃ := D.flip.misses h.feasible Z
    rw [tri_rotate w v u,tri_swap v u w] at hd₃
    simp [W,hd₁,hd₂,hd₃]
  · intro T ht
    simp only [W,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact D.paid h ho.feasible hsub M X (out _ (by simp) X.witness.classed)
    · exact D.paid h ho.feasible hsub M Y (out _ (by simp) Y.witness.classed)
    · exact D.flip.paid h ho.feasible hsub M.flip Z (out _ (by simp) Z.witness.classed)
  · rw [hW3]
    simp
    have := M.score_eq
    omega

end Twin
end Tuza.ColorPlan
