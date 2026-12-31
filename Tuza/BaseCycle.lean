import Tuza.BaseReturn
import Tuza.MarkedChord

/-! # Six witnesses including one full contact on a released base -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

namespace ThreeFrame
variable (hn' : NoOuterChords G F x y z)
include M h hn'

theorem outside_after {l m u : V} (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hocc : occupied H ⊆ extended G F) (hl : l ∈ [a,b,c])
    (he : s(l,m) ∈ occupied (tripleD a b c x y z))
    (w : C.HasBasicTip l m u) :
    AtDemand G H (tripleD a b c x y z) l m u ∧ u ∉ sixPoints a b c x y z := by
  have he' := he
  rw [occupied_eq] at he'
  have hu := (M.basic_out h hl he' w (fun hm q => q.2 (hn' _ hm q.1))).2
  obtain ⟨_,hw,hr⟩ := w.freed_of_subset hocc
  exact ⟨hw.ready ho.feasible hsub (M.deleted.trans hsub) inside hu he hr,hu⟩

theorem no_base_first (hcy : CycleSix (C.HasBaseTip a x) (C.HasBasicTip b x)
    (C.HasBasicTip b z) (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y)) :
    False := by
  obtain ⟨v,u0,u1,u2,u3,u4,w,w0,w1,w2,w3,w4,hv0,h01,h12,h23,h34,h4v⟩ := hcy
  obtain ⟨H,U,d,ho,hsub,hocc,hde,R⟩ := w.opening h M.abx (tip_edge _ _ _)
  have L := M.deleted_singles hsub
  have hn := M.nodup
  simp at hn
  have clean {e} (he : e ∈ occupied (tripleD a b c x y z)) (hne : e ≠ s(a,x)) :
      e ∉ tri a x v := fun hm => hne (R.only ho.feasible L he hm)
  have he0 : s(b,x) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨h0,ht0⟩ := M.outside_after h hn' ho hsub hocc (by simp) he0 w0
  have he1 : s(b,z) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨h1,ht1⟩ := M.outside_after h hn' ho hsub hocc (by simp) he1 w1
  have he2 : s(c,z) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨h2,ht2⟩ := M.outside_after h hn' ho hsub hocc (by simp) he2 w2
  have he3 : s(c,y) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨h3,ht3⟩ := M.outside_after h hn' ho hsub hocc (by simp) he3 w3
  have he4 : s(a,y) ∈ occupied (tripleD a b c x y z) := by simp [occupied_eq,book_sides]
  obtain ⟨h4,ht4⟩ := M.outside_after h hn' ho hsub hocc (by simp) he4 w4
  have hw := Prepared.baseFirst M.nodup h0 ht0 h1 ht1 h2 ht2 h3 ht3 h4 ht4 h01 h12 h23 h34
    (clean he0 (by simp only [ne_eq,Sym2.eq_iff]; grind only)) hv0.symm
    (clean he1 (by simp only [ne_eq,Sym2.eq_iff]; grind only))
    (clean he2 (by simp only [ne_eq,Sym2.eq_iff]; grind only))
    (clean he3 (by simp only [ne_eq,Sym2.eq_iff]; grind only))
    (clean he4 (by simp only [ne_eq,Sym2.eq_iff]; grind only)) h4v
  refine R.trade ho L M.group_count M.abc central_in (by simp [occupied_eq,book_sides])
    (by simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff]; grind only) hw ?_
  simp only [biUnion_insert,id_eq,biUnion_empty,mem_union,notMem_empty,or_false]
  rintro (hm|hm|hm|hm|hm)
  · exact w4.repeated L hsub he4 R.off hde hm
  · exact w3.repeated L hsub he3 R.off hde hm
  · exact w2.repeated L hsub he2 R.off hde hm
  · exact w1.repeated L hsub he1 R.off hde hm
  · exact w0.repeated L hsub he0 R.off hde hm

end ThreeFrame
end Tuza.ColorPlan
