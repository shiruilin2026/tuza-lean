import Tuza.ReserveAvoid

/-! # Turning local separation into a single exposure for six witnesses -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z : V} (M : C.ThreeFrame E a b c x y z)
    (h : IsOptimal (triangles G) F) (hn : C.NoChords x y z)
variable {p q p' q' p'' q'' : V → Prop} {R T J : Finset (Sym2 V)} {r s : Sym2 V}
    {u v : V} {i : PageGroup (Sym2 V)}

def SparseRequests (C : ColorPlan G F) (R : Finset (Sym2 V)) : Prop :=
  ∀ i ∈ C.B, (R ∩ C.zone i).card ≤ 1

theorem SparseRequests.one (C : ColorPlan G F) (r : Sym2 V) : C.SparseRequests {r} := by
  intro i _
  exact (card_le_card inter_subset_left).trans (card_singleton _).le

theorem SparseRequests.add (hR : C.SparseRequests R) (hr : ∀ s ∈ R, C.Separate r s) :
    C.SparseRequests (insert r R) := by
  intro i hi
  by_cases hm : r ∈ C.zone i
  · apply le_trans (b := ({r} : Finset _).card) _ (card_singleton _).le
    apply card_le_card
    intro t ht
    obtain ⟨ht,hz⟩ := mem_inter.mp ht
    exact mem_singleton.mpr ((mem_insert.mp ht).resolve_right fun hw => hr _ hw i hi hm hz)
  · rw [insert_inter_of_notMem hm]
    exact hR i hi

theorem sparse_six {r0 r1 r2 r3 r4 r5 : Sym2 V}
    (d01 : C.Separate r0 r1)
    (d02 : C.Separate r0 r2)
    (d03 : C.Separate r0 r3)
    (d04 : C.Separate r0 r4)
    (d05 : C.Separate r0 r5)
    (d12 : C.Separate r1 r2)
    (d13 : C.Separate r1 r3)
    (d14 : C.Separate r1 r4)
    (d15 : C.Separate r1 r5)
    (d23 : C.Separate r2 r3)
    (d24 : C.Separate r2 r4)
    (d25 : C.Separate r2 r5)
    (d34 : C.Separate r3 r4)
    (d35 : C.Separate r3 r5)
    (d45 : C.Separate r4 r5)
    : C.SparseRequests {r0,r1,r2,r3,r4,r5} := by
  have H := SparseRequests.one C r5
  have H := H.add (r := r4) (by simp [d45])
  have H := H.add (r := r3) (by simp [d34,d35])
  have H := H.add (r := r2) (by simp [d23,d24,d25])
  have H := H.add (r := r1) (by simp [d12,d13,d14,d15])
  have H := H.add (r := r0) (by simp [d01,d02,d03,d04,d05])
  exact H

include M h hn in
theorem ThreeFrame.no_separated {u0 u1 u2 u3 u4 u5 : V} {r0 r1 r2 r3 r4 r5 : Sym2 V}
    (w0 : C.OpenTip a x u0 r0)
    (w1 : C.OpenTip b x u1 r1)
    (w2 : C.OpenTip b z u2 r2)
    (w3 : C.OpenTip c z u3 r3)
    (w4 : C.OpenTip c y u4 r4)
    (w5 : C.OpenTip a y u5 r5)
    (h0 : u0 ≠ u1) (d0 : C.Separate r0 r1)
    (h1 : u1 ≠ u2) (d1 : C.Separate r1 r2)
    (h2 : u2 ≠ u3) (d2 : C.Separate r2 r3)
    (h3 : u3 ≠ u4) (d3 : C.Separate r3 r4)
    (h4 : u4 ≠ u5) (d4 : C.Separate r4 r5)
    (h5 : u5 ≠ u0) (d5 : C.Separate r5 r0)
    : False := by
  have hd := M.nodup
  simp at hd
  have h02 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w0 w2
  have h03 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w0 w3
  have h04 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w0 w4
  have h13 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w1 w3
  have h14 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w1 w4
  have h15 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w1 w5
  have h24 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w2 w4
  have h25 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w2 w5
  have h35 := M.reserve_far h hn (by simp [book_sides]) (by simp [book_sides])
    (by grind only) w3 w5
  have hs := sparse_six d0 h02 h03 h04 d5.flip d1 h13 h14 h15 d2 h24 h25 d3 h35 d4
  exact M.no_sparse_cycle h hn hs ⟨u0,u1,u2,u3,u4,u5,
    .inr ⟨r0,by simp,w0⟩,
    .inr ⟨r1,by simp,w1⟩,
    .inr ⟨r2,by simp,w2⟩,
    .inr ⟨r3,by simp,w3⟩,
    .inr ⟨r4,by simp,w4⟩,
    .inr ⟨r5,by simp,w5⟩,
    h0,h1,h2,h3,h4,h5⟩

end Tuza.ColorPlan
