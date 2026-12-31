import Tuza.PackCycle
import Tuza.ThreeRemoved
import Tuza.CycleLists

/-! # The simultaneous six-witness exchange without a base contact -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)

/-- The partner stays ordinary and the tagged edge has been exposed in H. -/
def FreedTip (C : ColorPlan G F) (H : GroupFamily (Sym2 V)) (l m t : V) : Prop :=
  ∃ r, C.OpenTip l m t r ∧ r ∉ occupied H

theorem HasBasicTip.freed {l m t : V} (w : C.HasBasicTip l m t) : C.FreedTip F l m t := by
  obtain ⟨k,hk⟩ := w
  exact ⟨k,hk.openTip,fun hm => hk.2.1 (mem_union_left _ hm)⟩

namespace ThreeFrame
include M h hn
theorem prepare_tip {l m t : V} (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (he : s(l,m) ∈ tri a b x ∪ tri a c y ∪ tri b c z)
    (ht : C.FreedTip H l m t) :
    AtDemand G H (tripleD a b c x y z) l m t ∧ t ∉ sixPoints a b c x y z := by
  obtain ⟨r,hw,hr⟩ := ht
  obtain ⟨k,hk⟩ := hw.classed
  have hm : r ∈ tri l m t := by
    obtain ⟨_,_,heq⟩ := hw.edge
    simp [heq]
  have hu : t ∉ sixPoints a b c x y z := by
    simpa [sixPoints] using M.external_on h.feasible hn he hw.triangle hm hk
  exact ⟨hw.ready ho.feasible hsub (M.deleted.trans hsub) inside hu
    (by rw [occupied_eq]; exact he) hr,hu⟩

theorem no_freed_cycle (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hcy : CycleSix (C.FreedTip H a x) (C.FreedTip H b x) (C.FreedTip H b z) (C.FreedTip H c z) (C.FreedTip H c y) (C.FreedTip H a y)) : False := by
  obtain ⟨_,_,_,_,_,_,w0,w1,w2,w3,w4,w5,h01,h12,h23,h34,h45,h50⟩ := hcy
  obtain ⟨h0,ht0⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides]) w0
  obtain ⟨h1,ht1⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides]) w1
  obtain ⟨h2,ht2⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides]) w2
  obtain ⟨h3,ht3⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides]) w3
  obtain ⟨h4,ht4⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides]) w4
  obtain ⟨h5,ht5⟩ := M.prepare_tip h hn ho hsub (by simp [book_sides]) w5
  obtain ⟨Q,hp⟩ := Prepared.cycle M.nodup h0 ht0 h1 ht1 h2 ht2 h3 ht3 h4 ht4 h5 ht5
    h01 h50.symm h12 h23 h34 h45
  exact M.impossible ho hsub hp

theorem no_basic_cycle (hcy : CycleSix (C.HasBasicTip a x) (C.HasBasicTip b x) (C.HasBasicTip b z) (C.HasBasicTip c z) (C.HasBasicTip c y) (C.HasBasicTip a y)) : False := by
  obtain ⟨u,v,w,r,s,t,w0,w1,w2,w3,w4,w5,hadj⟩ := hcy
  exact M.no_freed_cycle h hn h sdiff_subset
    ⟨u,v,w,r,s,t,w0.freed,w1.freed,w2.freed,w3.freed,w4.freed,w5.freed,hadj⟩

theorem no_two_lists
    (l0 : Two (C.HasBasicTip a x))
    (l1 : Two (C.HasBasicTip b x))
    (l2 : Two (C.HasBasicTip b z))
    (l3 : Two (C.HasBasicTip c z))
    (l4 : Two (C.HasBasicTip c y))
    (l5 : Two (C.HasBasicTip a y)) : False :=
  M.no_basic_cycle h hn (cycle_six l0 l1 l2 l3 l4 l5)

end ThreeFrame
end Tuza.ColorPlan
