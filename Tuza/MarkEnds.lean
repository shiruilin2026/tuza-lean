import Tuza.PaidLists

/-! # Locating a conflict between two requests on a chordless cycle -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}

/-- The mark passes through the terminal rather than the extra. -/
structure AtTerminal (C : ColorPlan G F) (b a x : V) (r : Sym2 V) : Prop where
  data : C.FirstMark b a x r
  tip : ∃ u, r = s(b,u) ∧ C.OpenTip b x u r

theorem OpenTip.side (w : C.OpenTip a x u r) : r = s(a,u) ∨ r = s(x,u) := by
  obtain ⟨f,_,heq⟩ := w.edge
  obtain ⟨hu,hv⟩ := w.ends heq
  obtain ⟨t,ht,he⟩ := tip_end (heq ▸ w.triangle : {s(a,x),f,r} ∈ triangles G) hu hv
  rw [Sym2.mem_iff] at ht
  rcases ht with rfl|rfl
  · exact .inl he
  · exact .inr he

theorem ChosenPair.through (A : C.ChosenPair a b x p q R) (hr : r ∈ R) :
    ∃ l ∈ [a,b,x], l ∈ r ∧ (l = b → a ≠ b → x ≠ b → C.AtTerminal b a x r) := by
  rcases A.info r hr with w|w
  · obtain ⟨t,ht⟩ := w.2.1
    rcases ht.side with hh|hh
    · exact ⟨a,by simp,by simp [hh],fun he hn => False.elim (hn he)⟩
    · exact ⟨x,by simp,by simp [hh],fun he _ hn => False.elim (hn he)⟩
  · obtain ⟨t,ht⟩ := w.2.1
    rcases ht.side with hh|hh
    · exact ⟨b,by simp,by simp [hh],fun _ _ _ => ⟨w,t,hh,ht⟩⟩
    · exact ⟨x,by simp,by simp [hh],fun he _ hn => False.elim (hn he)⟩

theorem OpenTip.zone_end (hi : i ∈ C.B) (hr : r ∈ C.zone i) (hu : u ∈ r) : OnGroup i u := by
  rw [zone,ite_eq_left hi] at hr
  exact block_endpoint (C.closes i hi).1 hr hu

theorem AtTerminal.avoid_adjacent (A : C.AtTerminal b a x r)
    (hh : IsFeasible (triangles G) F) (ht : r = s(b,u))
    (w : C.HasBasicTip b z v) : u ≠ v := by
  rintro rfl
  obtain ⟨k,hk⟩ := w
  obtain ⟨f,hf,heq⟩ := hk.openTip.edge
  obtain ⟨j,hj,hjr⟩ := C.inBlock r A.data.1
  have hm := tip_edge b z u
  rw [← ht,heq,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with he|he|he
  · rw [ht,Sym2.eq_iff] at he
    have := tri_distinct hk.1
    grind only
  · have hro := C.red_out hh (.inr A.data.1)
    exact hro (he.symm ▸ (mem_sdiff.mp hf).1)
  · exact hk.2.1 (he ▸ C.block_subset_extended hj hjr)

namespace ThreeFrame
include M h hn

theorem mark_joint (A : C.ChosenPair a b x p q R) (B : C.ChosenPair b c z p' q' T)
    (hi : i ∈ C.B) (hr : r ∈ R ∩ C.zone i) (hs : s ∈ T ∩ C.zone i) :
    C.AtTerminal b a x r ∧ C.AtTerminal b c z s := by
  obtain ⟨hr,hri⟩ := mem_inter.mp hr
  obtain ⟨hs,hsi⟩ := mem_inter.mp hs
  obtain ⟨l,hl,hlr,hlb⟩ := A.through hr
  obtain ⟨m,hm,hms,hmb⟩ := B.flip.through hs
  have hd := M.nodup
  simp at hd hl hm
  have eq : l = m := M.one_per_block h.feasible hn hi (by simp; grind only) (by simp; grind only)
    (OpenTip.zone_end hi hri hlr) (OpenTip.zone_end hi hsi hms)
  exact ⟨hlb (by grind only) (by grind only) (by grind only),
    hmb (by grind only) (by grind only) (by grind only)⟩

theorem mark_apart (D : C.ChosenPair c a y p q R)
    (hr : b ∈ r) (hs : s ∈ R) (hi : i ∈ C.B) (hri : r ∈ C.zone i) :
    s ∉ C.zone i := by
  intro hsi
  obtain ⟨m,hm,hms,_⟩ := D.through hs
  have hd := M.nodup
  simp at hd hm
  have eq : b = m := M.one_per_block h.feasible hn hi (by simp) (by simp; grind only)
    (OpenTip.zone_end hi hri hr) (OpenTip.zone_end hi hsi hms)
  grind only

end ThreeFrame
end Tuza.ColorPlan
