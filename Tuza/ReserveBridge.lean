import Tuza.SafeReserve

/-! # The medium pair adjacent to a reserve-strong single -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

def BasicOrBase (C : ColorPlan G F) (a x u : V) : Prop :=
  C.HasBasicTip a x u ∨ ∃ d s, C.BaseOption a x u d s

def PaidTip (C : ColorPlan G F) (r : Sym2 V) (a x u : V) : Prop :=
  C.TipsIn {r} a x u ∨ C.FundedBase {r} a x u

include h in
theorem MediumFirst.choices (A : C.MediumFirst a b x) (hs : {tri a b x} ∈ F) :
    Two (C.BasicOrBase a x) := by
  obtain ⟨u,hu⟩ := A.short
  obtain ⟨_,_,hk,_⟩ := A.bases
  obtain ⟨v,d,s,w,_⟩ := hk.option
  have wu := (hu _).mpr rfl
  exact ⟨u,v,.inl wu,.inr ⟨d,s,w⟩,fun he =>
    w.tip.not_basic h hs (tip_edge _ _ _) (he ▸ wu)⟩

include h in
theorem MediumPair.bridge (A : C.MediumPair a b x) (hs : {tri a b x} ∈ F) (t : V) :
    ∃ u v, u ≠ v ∧ v ≠ t ∧
      (C.BasicOrBase a x u ∧ C.HasBasicTip b x v ∨
       C.HasBasicTip a x u ∧ C.BasicOrBase b x v) := by
  rcases A with A|A
  · obtain ⟨v,hv,hvt⟩ := A.long.avoid t
    obtain ⟨u,hu,huv⟩ := (A.choices h hs).avoid v
    exact ⟨u,v,huv,hvt,.inl ⟨hu,hv⟩⟩
  obtain ⟨v,hv,hvt⟩ := (A.choices h (by rw [tri_swap]; exact hs)).avoid t
  obtain ⟨u,hu,huv⟩ := A.long.avoid v
  exact ⟨u,v,huv,hvt,.inr ⟨hu,hv⟩⟩

theorem SafeReserve.in_tips (w : C.SafeReserve b x u r) : C.TipsIn {r} b x u :=
  .inr ⟨r,by simp,w.tip⟩

namespace ThreeFrame
include M h hn

theorem bridge_end (hr : r ∈ C.marks)
    (hc : CycleSix (C.PaidTip r a x) (C.TipsIn {r} b x) (C.TipsIn {r} b z)
      (C.TipsIn {r} c z) (C.TipsIn {r} c y) (C.TipsIn {r} a y)) : False := by
  have hs : C.SparseRequests {r} := .small (by simp)
  obtain ⟨u0,u1,u2,u3,u4,u5,h0|h0,hw⟩ := hc
  · exact M.no_sparse_cycle h hn hs ⟨u0,u1,u2,u3,u4,u5,h0,hw⟩
  · exact M.no_mixed_first h hn hs (singleton_subset_iff.mpr hr) ⟨u0,u1,u2,u3,u4,u5,h0,hw⟩

theorem bridge_start (A : C.ReserveData b a x) (hw : C.BasicOrBase b z v) :
    ∃ u r, C.SafeReserve b x u r ∧ u ≠ v ∧ C.PaidTip r b z v := by
  rcases hw with w|⟨d,s,w⟩
  · obtain ⟨u,r,hu,hn'⟩ := A.choice h.feasible v
    exact ⟨u,r,hu,hn',.inl (.inl w)⟩
  obtain ⟨u,r,hu,hn',hf⟩ := M.safe_neighbor h hn A w
  exact ⟨u,r,hu,hn',.inr hf⟩

theorem bridge_other {l m : V} (hu : C.SafeReserve b x u r) (hw : C.BasicOrBase l m v)
    (hl : l ∈ [a,c,y,z]) (hm : m ∈ [a,c,y,z]) : C.PaidTip r l m v := by
  rcases hw with w|⟨d,s,w⟩
  · exact .inl (.inl w)
  exact .inr (M.safe_far h hn hu w hl hm)


theorem bridge_2 (A : C.ReserveData b a x)
    {u2 u3 u4 u5 : V}
    (w2 : C.BasicOrBase b z u2) (w3 : C.HasBasicTip c z u3) (w4 : C.HasBasicTip c y u4) (w5 : C.HasBasicTip a y u5)
    (h23 : u2 ≠ u3) (h34 : u3 ≠ u4) (h45 : u4 ≠ u5) : False := by
  obtain ⟨u1,r,w1,h12,p2⟩ := M.bridge_start h hn A w2
  obtain ⟨u0,w0,h01,h05⟩ := A.long.avoid u1 u5
  exact M.spin.spin.bridge_end h hn.spin.spin w1.marked
    ⟨u2,u3,u4,u5,u0,u1,p2,.inl w3,.inl w4,.inl w5,.inl w0,w1.in_tips,
     h23,h34,h45,h05.symm,h01,h12⟩

theorem bridge_3 (A : C.ReserveData b a x)
    {u2 u3 u4 u5 : V}
    (w2 : C.HasBasicTip b z u2) (w3 : C.BasicOrBase c z u3) (w4 : C.HasBasicTip c y u4) (w5 : C.HasBasicTip a y u5)
    (h23 : u2 ≠ u3) (h34 : u3 ≠ u4) (h45 : u4 ≠ u5) : False := by
  obtain ⟨u1,r,w1,h12⟩ := A.choice h.feasible u2
  have p3 := M.bridge_other h hn w1 w3 (by simp) (by simp)
  obtain ⟨u0,w0,h01,h05⟩ := A.long.avoid u1 u5
  exact M.spin.spin.swapAB.bridge_end h hn.spin.spin.swapAB w1.marked
    ⟨u3,u2,u1,u0,u5,u4,p3,.inl w2,w1.in_tips,.inl w0,.inl w5,.inl w4,
     h23.symm,h12.symm,h01.symm,h05,h45.symm,h34.symm⟩

theorem bridge_4 (A : C.ReserveData b a x)
    {u2 u3 u4 u5 : V}
    (w2 : C.HasBasicTip b z u2) (w3 : C.HasBasicTip c z u3) (w4 : C.BasicOrBase c y u4) (w5 : C.HasBasicTip a y u5)
    (h23 : u2 ≠ u3) (h34 : u3 ≠ u4) (h45 : u4 ≠ u5) : False := by
  obtain ⟨u1,r,w1,h12⟩ := A.choice h.feasible u2
  have p4 := M.bridge_other h hn w1 w4 (by simp) (by simp)
  obtain ⟨u0,w0,h01,h05⟩ := A.long.avoid u1 u5
  exact M.spin.bridge_end h hn.spin w1.marked
    ⟨u4,u5,u0,u1,u2,u3,p4,.inl w5,.inl w0,w1.in_tips,.inl w2,.inl w3,
     h45,h05.symm,h01,h12,h23,h34⟩

theorem bridge_5 (A : C.ReserveData b a x)
    {u2 u3 u4 u5 : V}
    (w2 : C.HasBasicTip b z u2) (w3 : C.HasBasicTip c z u3) (w4 : C.HasBasicTip c y u4) (w5 : C.BasicOrBase a y u5)
    (h23 : u2 ≠ u3) (h34 : u3 ≠ u4) (h45 : u4 ≠ u5) : False := by
  obtain ⟨u1,r,w1,h12⟩ := A.choice h.feasible u2
  have p5 := M.bridge_other h hn w1 w5 (by simp) (by simp)
  obtain ⟨u0,w0,h01,h05⟩ := A.long.avoid u1 u5
  exact M.swapBC.bridge_end h hn.swapBC w1.marked
    ⟨u5,u4,u3,u2,u1,u0,p5,.inl w4,.inl w3,.inl w2,w1.in_tips,.inl w0,
     h45.symm,h34.symm,h23.symm,h12.symm,h01.symm,h05⟩

theorem reserve_before_medium (A : C.ReserveData b a x)
    (B : C.MediumPair b c z) (D : C.StandardPair c a y) : False := by
  obtain ⟨u4,u5,w4,w5,h45⟩ := D.neighbors h (by rw [tri_swap]; exact M.acy)
  obtain ⟨u2,u3,h23,h34,⟨w2,w3⟩|⟨w2,w3⟩⟩ := B.bridge h M.bcz u4
  · exact M.bridge_2 h hn A w2 w3 w4 w5 h23 h34 h45
  · exact M.bridge_3 h hn A w2 w3 w4 w5 h23 h34 h45

theorem reserve_after_medium (A : C.ReserveData b a x)
    (B : C.StandardPair b c z) (D : C.MediumPair c a y) : False := by
  obtain ⟨u2,u3,w2,w3,h23⟩ := B.neighbors h M.bcz
  obtain ⟨u5,u4,h54,h43,⟨w5,w4⟩|⟨w5,w4⟩⟩ := D.flip.bridge h M.acy u3
  · exact M.bridge_5 h hn A w2 w3 w4 w5 h23 h43.symm h54.symm
  · exact M.bridge_4 h hn A w2 w3 w4 w5 h23 h43.symm h54.symm

end ThreeFrame
end Tuza.ColorPlan

