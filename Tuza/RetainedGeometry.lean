import Tuza.OptionPair

/-! # Geometry of a fixed exterior option across a priority join (§9.2) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)}
    {e f g k r s t a b p q : Sym2 V} {u v w x y c : V}
    (h : IsOptimal (triangles G) F)

def NoBasicOff (C : ColorPlan G F) (S : Finset (Sym2 V)) (f : Sym2 V) : Prop :=
  ∀ e ∈ S, e ≠ f → ∀ k, ¬ C.BasicKey e k

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (B : C.SideContact (tri u w y) s(u, w) k b s)
    (hn : [u, v, w, x, y].Nodup)
    (X : C.NoBasicOff (tri u v x) s(u, v))
    (hs : s ∉ extended G F) (hst : s ≠ s(v, w))

include J B h hn X hs hst in
/-- The fixed exterior contact, unless it uses the joining red,
has its tip outside both singles. -/
theorem fixed_tip_out (hb : c ∈ b) (hc : c ∈ s) : c ≠ u ∧ c ≠ v ∧ c ≠ x := by
  have hco := C.tip_outside h.feasible J.right B.edge B.triangle
    (k := s) (.inl ⟨hs,rfl⟩) hb hc
  have hcu : c ≠ u := fun hh => hco ⟨_,by simpa using J.second,by simp [hh]⟩
  have hcw : c ≠ w := fun hh => hco ⟨_,by simpa using J.second,by simp [hh]⟩
  have hcy : c ≠ y := fun hh => hco ⟨_,by simpa using tip_edge u w y,by simp [hh]⟩
  have hn' := hn
  simp at hn'
  obtain ⟨m,n,d,hk,hb',hs',hform⟩ := named_contact B.triangle rfl
  have hkm : s(m, n) = s(u, y) ∨ s(m, n) = s(w, y) := hk ▸ B.side
  rw [Sym2.eq_iff,Sym2.eq_iff] at hkm
  rw [hb',Sym2.mem_iff] at hb
  rw [hs',Sym2.mem_iff] at hc
  have hcd : c = d := by grind only
  subst d
  have hm : s(m, c) ∉ tri u v x := hb' ▸ (B.out h.feasible J.left).1
  have hns : s(n, c) ∉ tri u v x := hs' ▸ (B.out h.feasible J.left).2
  have hbt := B.avoid_outer J.outer
  rw [hb',ne_eq,Sym2.eq_iff] at hbt
  rw [hs',ne_eq,Sym2.eq_iff] at hst
  have hcv : c ≠ v := by
    simp only [book_sides,mem_insert,mem_singleton,Sym2.eq_iff] at hm hns
    grind only
  refine ⟨hcu,hcv,?_⟩
  rintro rfl
  have hnx : G.Adj n c := triangle_subset_edges G (e := s(n, c)) B.triangle (by simp [hs'])
  have hnuc : n ≠ u := fun hh => hns (by rw [hh]; exact tip_edge _ _ _)
  rcases (show n = u ∨ n = w ∨ n = y by grind only) with hnu|hnw|hny
  · exact hnuc hnu
  · subst n
    have hvw : G.Adj v w := triangle_subset_edges G (e := s(v, w)) J.contact (by simp)
    have hvc : s(v, c) ∈ tri u v c := by simp [tri]
    have hvc' : G.Adj v c := triangle_subset_edges G
      ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) hvc
    have ht := triangle_mem G hvc' hnx.symm hvw.symm
    rw [book_sides,Sym2.eq_swap (a := c) (b := w),← hs'] at ht
    exact C.no_two_loose h (C.single_nonbase h.feasible J.left hvc) ht
      (k := s(v, w)) (l := s) (.inl ⟨J.outer,rfl⟩) (.inl ⟨hs,rfl⟩)
  · subst n
    have huc := tip_edge u v c
    have huy := tip_edge u w y
    have huc' : G.Adj u c := triangle_subset_edges G
      ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) huc
    have huy' : G.Adj u y := triangle_subset_edges G
      ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) huy
    have ht := triangle_mem G huc' hnx.symm huy'.symm
    rw [book_sides,Sym2.eq_swap (a := c) (b := y),← hs'] at ht
    exact X _ huc (by rw [ne_eq,Sym2.eq_iff]; grind only) s
      ⟨hs,_,C.single_nonbase h.feasible J.right huy,ht⟩

end PriorityJoin
end Tuza.ColorPlan
