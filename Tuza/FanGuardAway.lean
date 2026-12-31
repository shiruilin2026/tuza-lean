import Tuza.FanGate

/-! # The paired inputs avoid both singles of the fan exchange (Lemma 10.2) -/
namespace Tuza.ColorPlan
open Finset Sym2 Adjacent
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {I J K : PageGroup (Sym2 V)}
  {u v x w y b r i j p q : V} {d e : Sym2 V}

theorem FanGate.inputs_away
    (M : C.FanGate u v x w y)
    (h : IsOptimal (triangles G) F) (ho : IsOptimal (triangles G) H) (hsub : F \ C.B ⊆ H)
    (hwr : s(v,w) ∉ occupied H) (hk : K ∈ books H)
    (A : Side G H (tri u w y) I K i p r d)
    (B : Side G H (tri u w y) J K j q b e)
    (hj : J ∈ books (F \ C.B))
    (ha : s(i,p) = s(u,y)) (hb : s(j,q) = s(w,y))
    (hd : d ∉ core H) (he : e ∉ core H) (hpages : ∀ z ∈ K, d ∈ z ∨ e ∈ z)
    (hap : Apart d e) (hbase : Apart s(i,r) s(j,b))
    (hdis : Disjoint (tri i p r) (tri j q b))
    (hY : Disjoint (tri u v w) (tri i p r)) (hZ : Disjoint (tri u v w) (tri j q b)) :
    ¬Near (tri u v x) (tri u w y) d ∧ ¬Near (tri u v x) (tri u w y) e := by
  have hs := hsub (C.single_ordinary M.single)
  have ht := hsub (C.single_ordinary M.other)
  have hW : tri u v w ∈ triangles G := by rw [book_sides]; exact M.triad
  have hrb := A.distinct_tip ho.feasible ht B hdis
  have hvr : v ≠ r := by
    intro heq
    have hv := triangle_ends A.contact (show s(u,y) ∈ _ by rw [← ha]; simp [tri])
      (tip_edge _ _ _) (by simp : u ∈ _) (by simp [heq] : v ∈ _) (tri_distinct hW).1
    exact disjoint_left.mp hY (by simp [tri] : s(u,v) ∈ _) hv
  have hvb : v ≠ b := by
    intro heq
    have hv := triangle_ends B.contact (tip_edge _ _ _)
      (show s(w,y) ∈ _ by rw [← hb]; simp [tri]) (by simp [heq] : v ∈ _)
      (by simp : w ∈ _) (tri_distinct hW).2.1
    exact disjoint_left.mp hZ (by simp [tri] : s(v,w) ∈ _) hv
  rcases Sym2.eq_iff.mp ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨hvd,hxd⟩ := IsOptimal.guard_u ho.feasible hs A
    obtain ⟨hve,hxe⟩ := M.through_w h.feasible hj B.base B.closing
    exact ⟨far_of_ends ho.feasible ht A hvd hxd,far_of_ends ho.feasible ht B hve hxe⟩
  · obtain ⟨hvd,hxd⟩ := IsOptimal.guard_u ho.feasible hs A
    have hve := ho.guard_v_second hW hwr B
    have hxe := fun hx => ho.guard_x_y_second hs ht hW hwr hk A B hd he hpages hap
      hx hvd hve hvr hvb hrb M.ne
    exact ⟨far_of_ends ho.feasible ht A hvd hxd,far_of_ends ho.feasible ht B hve hxe⟩
  · have hvd := ho.guard_v_first ht hW hwr A hd hvr
    obtain ⟨hve,hxe⟩ := M.through_w h.feasible hj B.base B.closing
    have hxd := fun hx => ho.guard_x_y_first hs ht hW hwr hk A B hd he hpages hap
      hx hvd hve hvr hvb hrb M.ne
    exact ⟨far_of_ends ho.feasible ht A hvd hxd,far_of_ends ho.feasible ht B hve hxe⟩
  · exact False.elim (hbase j (by simp) (by simp))

end Tuza.ColorPlan
