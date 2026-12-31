import Tuza.MarkEnds

/-! # Resolving adjacent short demands whose marks use the same block -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}

theorem NoChords.swapAB (hn : C.NoChords x y z) : C.NoChords x z y := by
  unfold NoChords
  rw [tri_swap_last]
  exact hn

theorem NoChords.swapBC (hn : C.NoChords x y z) : C.NoChords y x z := by
  unfold NoChords
  rw [tri_swap]
  exact hn

theorem NoChords.spin (hn : C.NoChords x y z) : C.NoChords y z x := hn.swapBC.swapAB

omit [DecidableEq V] [Fintype V] in
theorem ListPair.forward (ht : (Two p ∧ Two q) ∨ (Three p ∧ ∃ v, q v)) (u : V) :
    ∃ y z, p y ∧ q z ∧ u ≠ y ∧ y ≠ z := by
  rcases ht with ⟨hp,hq⟩|⟨hp,z,hz⟩
  · obtain ⟨y,hy,hne⟩ := hp.avoid u
    obtain ⟨z,hz,hne'⟩ := hq.avoid y
    exact ⟨y,z,hy,hz,hne.symm,hne'.symm⟩
  · obtain ⟨y,hy,hne,hne'⟩ := hp.avoid u z
    exact ⟨y,z,hy,hz,hne.symm,hne'⟩

namespace ThreeFrame
include M h hn
theorem clash_side (A : C.AtTerminal b a x r) (B : C.AtTerminal b c z s)
    (D : C.ChosenPair c a y p q R)
    (hp : (Two p ∧ Two q) ∨ (Three p ∧ ∃ v, q v)) : False := by
  obtain ⟨u,hr,hw⟩ := A.tip
  have hb : b ∈ r := by simp [hr]
  have hsparse (i) (hi : i ∈ C.B) : ((insert r R) ∩ C.zone i).card ≤ 1 := by
    apply card_le_one.mpr
    intro l hl m hm
    obtain ⟨hl,hli⟩ := mem_inter.mp hl
    obtain ⟨hm,hmi⟩ := mem_inter.mp hm
    rcases mem_insert.mp hl with rfl|hl <;> rcases mem_insert.mp hm with e|hm
    · exact e.symm
    · exact False.elim (M.mark_apart h hn D hb hm hi hli hmi)
    · subst m
      exact False.elim (M.mark_apart h hn D hb hl hi hmi hli)
    · exact card_le_one.mp D.size l hl m hm
  obtain ⟨v,hv⟩ := B.data.2.2.1
  obtain ⟨w,hw',hwv⟩ := B.data.2.2.2.avoid v
  obtain ⟨m,n,hm,hq,hwm,hmn⟩ := ListPair.forward hp w
  obtain ⟨t,ht,htn⟩ := A.data.2.2.2.avoid n
  have hm' : C.HasMarkedTip b x u := ⟨r,A.data.1,hw⟩
  have htu : t ≠ u := fun heq => hm'.not_basic h M.abx (by simp [tri])
    (tip_edge _ _ _) (heq ▸ ht)
  exact M.no_sparse_cycle h hn hsparse ⟨t,u,v,w,m,n,.inl ht,.inr ⟨r,by simp,hw⟩,
    .inl hv,.inl hw',(D.left m hm).weaken (subset_insert _ _),
    (D.right n hq).weaken (subset_insert _ _),htu,A.avoid_adjacent h.feasible hr hv,
    hwv.symm,hwm,hmn,htn.symm⟩

theorem clash (A : C.AtTerminal b a x r) (B : C.AtTerminal b c z s)
    (D : C.ChosenPair c a y p q R) : False := by
  rcases D.lists with ⟨hp,hq⟩|⟨hfix,hq⟩|⟨hp,hfix⟩
  · exact M.clash_side h hn A B D (.inl ⟨hp,hq⟩)
  · exact M.spin.spin.swapAB.clash_side h hn.spin.spin.swapAB B A D.flip
      (.inr ⟨hq,_,(hfix _).mpr rfl⟩)
  · exact M.clash_side h hn A B D (.inr ⟨hp,_,(hfix _).mpr rfl⟩)

end ThreeFrame
end Tuza.ColorPlan
