import Tuza.MediumSizes
import Tuza.BoundaryTips

/-! # Closing a four-demand path with the two lists of a medium single -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}
variable {d d' f k l : Sym2 V} {hinj : C.DistinctInputs}

theorem BaseOption.meets_zone (w : C.BaseOption a x u d r) (hi : i ∈ C.B)
    (hr : r ∈ C.zone i) : OnGroup i a ∨ OnGroup i x := by
  obtain ⟨_,_,he⟩ := w.data
  obtain ⟨t,ht,ht'⟩ := common_vertex_in_triangle w.triangle (by simp [he] : s(a,x) ∈ _)
    (by simp [he] : r ∈ _)
  rw [Sym2.mem_iff] at ht
  rcases ht with rfl|rfl
  · exact .inl (OpenTip.zone_end hi hr ht')
  · exact .inr (OpenTip.zone_end hi hr ht')

theorem WeakPair.in_tips (hw : WeakPair (C.HasBasicTip a x) (C.HasBasicTip b x))
    (R : Finset (Sym2 V)) : WeakPair (C.TipsIn R a x) (C.TipsIn R b x) := by
  rcases hw with ⟨⟨t,ht⟩,u,v,hu,hv,hn⟩|⟨⟨u,v,hu,hv,hn⟩,t,ht⟩
  · exact .inl ⟨⟨t,.inl ht⟩,u,v,.inl hu,.inl hv,hn⟩
  · exact .inr ⟨⟨u,v,.inl hu,.inl hv,hn⟩,t,.inl ht⟩

theorem Two.in_tips (hw : Two (C.HasBasicTip a x)) (R : Finset (Sym2 V)) :
    Two (C.TipsIn R a x) := by
  obtain ⟨u,v,hu,hv,hn⟩ := hw
  exact ⟨u,v,.inl hu,.inl hv,hn⟩

theorem SparseRequests.small (hc : R.card ≤ 1) : C.SparseRequests R :=
  fun _ _ => (card_le_card inter_subset_left).trans hc

namespace ThreeFrame
include M h hn

theorem mixed_short (hs : C.SparseRequests R) (hr : R ⊆ C.marks)
    (hc : CycleSix (C.ShortOption R a x) (C.HasBasicTip b x) (C.TipsIn R b z)
      (C.TipsIn R c z) (C.TipsIn R c y) (C.TipsIn R a y)) : False := by
  obtain ⟨p,q,r,s,t,u,hp,hq,hrem⟩ := hc
  rcases hp with hp|hp
  · exact M.no_sparse_cycle h hn hs ⟨p,q,r,s,t,u,.inl hp,.inl hq,hrem⟩
  · exact M.no_mixed_first h hn hs hr ⟨p,q,r,s,t,u,hp,.inl hq,hrem⟩

theorem off_base (ha : ∀ r ∈ R, ∃ t ∈ [b,c,y,z], t ∈ r) : C.OffBase R a x := by
  intro u d r w s hs i hi hr hsi
  obtain ⟨t,ht,ht'⟩ := ha _ hs
  have hti := OpenTip.zone_end hi hsi ht'
  have hd := M.nodup
  simp at hd ht
  have htF : t ∈ [a,b,c,x,y,z] := by simp; grind only
  rcases w.meets_zone hi hr with hv|hv
  · have := M.one_per_block h.feasible hn hi (by simp) htF hv hti
    grind only
  · have := M.one_per_block h.feasible hn hi (by simp) htF hv hti
    grind only

theorem medium_path (hi : C.DistinctInputs) (A : C.MediumFirst a b x)
    (hc : R.card ≤ 1) (hr : R ⊆ C.marks) (ha : ∀ r ∈ R, ∃ t ∈ [b,c,y,z], t ∈ r)
    (hp : PathFour (C.TipsIn R b z) (C.TipsIn R c z) (C.TipsIn R c y) (C.TipsIn R a y)) :
    False := by
  obtain ⟨hu,hv⟩ := A.sizes h M.abx hi hc (M.off_base h hn ha)
  exact M.mixed_short h hn (.small hc) hr (handle_gap hu A.long hv hp)

theorem medium_clear (A : C.MediumFirst a b x)
    (hp : PathFour (C.HasBasicTip b z) (C.HasBasicTip c z)
      (C.HasBasicTip c y) (C.HasBasicTip a y)) : False := by
  have h3 := A.three_short h M.abx
  obtain ⟨u,v,w,l,hu,hv,hw,hl,hadj⟩ := hp
  exact M.mixed_short h hn (R := ∅) (.small (by simp)) (empty_subset _)
    (handle_gap h3.first_two A.long (.inl h3) ⟨u,v,w,l,.inl hu,.inl hv,.inl hw,.inl hl,hadj⟩)

end ThreeFrame
end Tuza.ColorPlan
