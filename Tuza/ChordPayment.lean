import Tuza.ChordChoice

/-! # Scoring the insertions using one base at an end of a chord path (§5) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H D : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E T S : Finset (Sym2 V)}
    {a b c x y z u v w : V} {d e r s t k : Sym2 V} {U : PageGroup (Sym2 V)}

theorem BaseOption.not_key (W : C.BaseOption b x u d r) (h : IsOptimal (triangles G) F)
    (hs : {S} ∈ F) (he : s(b,x) ∈ S) (hk : C.BasicKey s(b,x) k) : k ∉ tri b x u := by
  obtain ⟨f,hc,heq⟩ := W.data
  intro hm
  rw [heq,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact hk.1 (mem_union_left _ (IsFeasible.single_sub hs he))
  · obtain ⟨i,hi,hfi,_⟩ := hc
    exact hk.1 (mem_union_left _ (support_subset_occupied
      (mem_sdiff.mp (mem_filter.mp (C.ordinary hi)).1).1 (fixed_subset _ hfi)))
  · exact C.basic_not_base h hs he hk
      ⟨f,d,k,hc,.inl ⟨hk.1,rfl⟩,W.red,heq ▸ W.triangle⟩

/-- The inserted packing P consists of the central and internal triangles.
Add the base witness T, and use Q for the remaining ordinary partners. -/
theorem BaseOpening.chord_trade {P Q : Finset (Finset (Sym2 V))} {n : ℕ}
    (R : BaseOpening G H U T e d) (ho : IsOptimal (triangles G) H)
    (L : DeletedSingles D H) (he : e ∈ occupied D)
    (hp : IsPacking (triangles G) P) (hc : ∀ X ∈ P, Disjoint T X)
    (hold : ∀ f ∈ P.biUnion id, f ∈ occupied H → f ∈ occupied D)
    (hdp : d ∉ P.biUnion id) (hdq : d ∉ Q.biUnion id)
    (hw : Prepared G H D (insert T P) Q n)
    (hpay : score D + 1 < 3 * (P.card + 1) + n) : False := by
  have hn : T ∉ P := by
    obtain ⟨e,he⟩ := (triangles_triple G).ne R.triangle
    exact fun hm => disjoint_left.mp (hc _ hm) he he
  have hlt : score D + 1 < 3 * (insert T P).card + Q.card := by
    rwa [card_insert_of_notMem hn,hw.size]
  refine ho.base_batch L.1 R.book (L.not_book R.book) R.closing R.off
    (hp.insert R.triangle hc) hw.pack hw.clear ?_ hdq ?_ hw.paid hlt.le (.inr hlt)
  · rw [biUnion_insert]
    exact fun hm => hdp ((mem_union.mp hm).resolve_left R.away)
  · intro f hf hfo
    rw [biUnion_insert] at hf
    rcases mem_union.mp hf with hm|hm
    · rcases R.old f hm hfo with rfl|hfix
      · exact .inl he
      · exact .inr hfix
    exact .inl (hold f hm hfo)

namespace ThreeFrame
variable (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
include M

theorem chord_middle_pack (hu : u ∉ sixPoints a b c x y z)
    (h₁ : AtDemand G H D b z v) (hv : v ∉ sixPoints a b c x y z)
    (h₂ : AtDemand G H D c z w) (hw : w ∉ sixPoints a b c x y z)
    (huv : u ≠ v) (hvw : v ≠ w) :
    Prepared G H D {tri b x u,tri a b c,tri a x y} {tri c z w,tri b z v} 2 := by
  have hn := M.nodup
  simp at hn
  have hq : Prepared G H D {tri b x u,tri a b c,tri a x y} ∅ 0 := .empty
  have hq := hq.add h₁ (by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨outside_separate (by simp) (by simp) (by simp) (by simp) hv hu
        (by rw [ne_eq,Sym2.eq_iff]; grind only) (.inl huv.symm),
      outside_clear hv (on_triangle (by simp) (by simp) (by simp))
        (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only),
      outside_clear hv (on_triangle (by simp) (by simp) (by simp))
        (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)⟩) (by simp)
  refine hq.add h₂ ?_ ?_
  · simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨outside_separate (by simp) (by simp) (by simp) (by simp) hw hu
        (by rw [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)),
      outside_clear hw (on_triangle (by simp) (by simp) (by simp))
        (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only),
      outside_clear hw (on_triangle (by simp) (by simp) (by simp))
        (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)⟩
  · simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact outside_separate (by simp) (by simp) (by simp) (by simp) hw hv
      (by rw [ne_eq,Sym2.eq_iff]; grind only) (.inl hvw.symm)

include h ho hsub in
theorem single_chord_pay (q : OuterEdge G F x y) (hfree : s(x,y) ∉ occupied H)
    (R : BaseOpening G H U (tri b x u) s(b,x) d)
    (hu : u ∉ sixPoints a b c x y z) (hdxy : d ≠ s(x,y))
    (hdv : d ∉ tri b z v) (hdw : d ∉ tri c z w)
    (h₁ : AtDemand G H (tripleD a b c x y z) b z v) (hv : v ∉ sixPoints a b c x y z)
    (h₂ : AtDemand G H (tripleD a b c x y z) c z w) (hw : w ∉ sixPoints a b c x y z)
    (huv : u ≠ v) (hvw : v ≠ w) : False := by
  have L := M.deleted_singles hsub
  have hn := M.nodup
  simp at hn
  have hd : Disjoint (tri a b c) (tri a x y) :=
    ((disjoint_union_right.mp M.chord_disjoint).1).symm
  have hne : tri a b c ≠ tri a x y := fun he => disjoint_left.mp hd
    (tip_edge _ _ _) (he ▸ tip_edge _ _ _)
  have hp : IsPacking (triangles G) {tri a b c,tri a x y} :=
    ((empty_packing _).insert (M.chord_triangle h.feasible q.1) (by simp)).insert M.abc
      (by simpa using hd)
  have kept {e : Sym2 V} (he : e ∈ ({tri a b c,tri a x y} : Finset _).biUnion id)
      (hne : e ≠ s(x,y)) : e ∈ occupied (tripleD a b c x y z) := by
    rw [occupied_eq]
    simp only [biUnion_insert,singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,
      mem_union] at he ⊢
    grind only
  refine R.chord_trade ho L (by simp [occupied_eq,tri]) hp ?_
    (fun e he heo => kept he (ne_of_mem_of_not_mem heo hfree))
    (fun hm => R.off (L.core_mem (kept hm hdxy))) ?_
    (M.chord_middle_pack hu h₁ hv h₂ hw huv hvw) ?_
  · simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨outside_clear hu (on_triangle (by simp) (by simp) (by simp))
        (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only),
      outside_clear hu (on_triangle (by simp) (by simp) (by simp))
        (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)⟩
  · simp [hdw,hdv]
  · rw [M.points,card_pair hne]; decide

include h in
theorem double_chord_pay (q : OuterEdge G F x y) (p : OuterEdge G F x z)
    (hk : C.BasicKey s(c,y) s(x,y)) (W : C.BaseOption c y u d r) : False := by
  have hcy : s(c,y) ∈ tri a c y := by simp [tri]
  have hxy := W.not_key h M.acy hcy hk
  obtain ⟨H,U,_,ho,hsub,hback,R,_⟩ := W.open_source h M.acy hcy
  have L := M.deleted_singles hsub
  have hn := M.nodup
  simp at hn
  have hd1 : Disjoint (tri a b c) (tri a x y) :=
    ((disjoint_union_right.mp M.chord_disjoint).1).symm
  have hd2 : Disjoint (tri a b c) (tri b x z) := by
    rw [tri_swap]
    exact ((disjoint_union_right.mp M.swapAB.chord_disjoint).1).symm
  have hd3 : Disjoint (tri a x y) (tri b x z) := by
    simp only [book_sides,disjoint_insert_left,disjoint_singleton_left,mem_insert,
      mem_singleton,Sym2.eq_iff]
    grind only
  have hp : IsPacking (triangles G) {tri a b c,tri a x y,tri b x z} := by
    refine IsPacking.insert ?_ M.abc (by simp [hd1,hd2])
    refine IsPacking.insert ?_ (M.chord_triangle h.feasible q.1) (by simp [hd3])
    exact (empty_packing _).insert (M.swapAB.chord_triangle h.feasible p.1) (by simp)
  have neq {S T : Finset (Sym2 V)} (hs : S ∈ triangles G) (hh : Disjoint S T) : S ≠ T := by
    obtain ⟨u,hu⟩ := (triangles_triple G).ne hs
    exact fun he => disjoint_left.mp hh hu (he ▸ hu)
  have hc : ({tri a b c,tri a x y,tri b x z} : Finset _).card = 3 := by
    simp [neq M.abc hd1,neq M.abc hd2,neq (M.chord_triangle h.feasible q.1) hd3]
  have kept {e : Sym2 V} (he : e ∈ ({tri a b c,tri a x y,tri b x z} : Finset _).biUnion id)
      (hex : e ≠ s(x,y)) (hex' : e ≠ s(x,z)) : e ∈ occupied (tripleD a b c x y z) := by
    rw [occupied_eq]
    simp only [biUnion_insert,singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,
      mem_union] at he ⊢
    grind only
  refine R.chord_trade ho L (by simp [occupied_eq,tri]) hp ?_
    (fun e he heo => kept he (ne_of_mem_of_not_mem (hback heo) q.2)
      (ne_of_mem_of_not_mem (hback heo) p.2))
    (fun hm => R.off (L.core_mem (kept hm (ne_of_mem_of_not_mem W.extended_mem q.2)
      (ne_of_mem_of_not_mem W.extended_mem p.2)))) (by simp) .empty ?_
  · intro X hX
    refine disjoint_left.mpr fun e he heX => ?_
    have heP : e ∈ ({tri a b c,tri a x y,tri b x z} : Finset _).biUnion id :=
      mem_biUnion.mpr ⟨X,hX,heX⟩
    have hne := ne_of_mem_of_not_mem he hxy
    have hne' : e ≠ s(x,z) := by
      rintro rfl
      simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at he
      grind only
    have hh := R.only ho.feasible L (kept heP hne hne') he
    subst e
    simp only [biUnion_insert,singleton_biUnion,id_eq,book_sides,mem_insert,mem_singleton,
      mem_union,Sym2.eq_iff] at heP
    grind only
  · rw [M.points,hc]; decide

end ThreeFrame
end Tuza.ColorPlan
