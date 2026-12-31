import Tuza.BaseGuardCount
import Tuza.OptionInput

/-! # One possible collision among the three options (§21) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)}
    {e f g k r s t a b p q : Sym2 V} {u v w x y c : V}
    (h : IsOptimal (triangles G) F)

def OtherEmpty (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e : Sym2 V) :=
  ∀ m ∈ S, m ≠ f → m ≠ e → C.basicTriangles m = ∅

theorem OtherEmpty.no_key (X : C.OtherEmpty S f e) (hm : k ∈ S)
    (hf : k ≠ f) (he : k ≠ e) (hh : C.BasicKey k r) : False := by
  obtain ⟨hr, p, hp, ht⟩ := hh
  have hm' := C.mem_basicTriangles.mpr ⟨ht, p, hp, r, hr, rfl⟩
  rw [X k hm hf he] at hm'
  exact notMem_empty _ hm'

namespace PriorityJoin
variable (J : C.PriorityJoin (tri u v x) (tri u w y) s(u, v) s(u, w) s(v, w))
    (B : C.SideContact (tri u w y) s(u, w) k b s)
    (hn : [u, v, w, x, y].Nodup)
    (X : C.OtherEmpty (tri u v x) s(u, v) s(v, x))
    (hs : s ∉ extended G F) (hst : s ≠ s(v, w))

include J B h hn X hs hst in
/-- The fixed exterior contact, unless it uses the joining red,
has its tip outside both singles. -/
theorem outer_fixed_tip (hb : c ∈ b) (hc : c ∈ s) : c ≠ u ∧ c ≠ v ∧ c ≠ x := by
  have hco := C.tip_outside h.feasible J.right B.edge B.triangle
    (k := s) (.inl ⟨hs, rfl⟩) hb hc
  have hcu : c ≠ u := fun hh => hco ⟨_, by simpa using J.second, by simp [hh]⟩
  have hcw : c ≠ w := fun hh => hco ⟨_, by simpa using J.second, by simp [hh]⟩
  have hcy : c ≠ y := fun hh => hco ⟨_, by simpa using tip_edge u w y, by simp [hh]⟩
  have hn' := hn
  simp at hn'
  obtain ⟨m, n, d, hk, hb', hs', hform⟩ := named_contact B.triangle rfl
  have hkm : s(m, n) = s(u, y) ∨ s(m, n) = s(w, y) := hk ▸ B.side
  rw [Sym2.eq_iff, Sym2.eq_iff] at hkm
  rw [hb', Sym2.mem_iff] at hb
  rw [hs', Sym2.mem_iff] at hc
  have hcd : c = d := by grind only
  subst d
  have hm : s(m, c) ∉ tri u v x := hb' ▸ (B.out h.feasible J.left).1
  have hns : s(n, c) ∉ tri u v x := hs' ▸ (B.out h.feasible J.left).2
  have hbt := B.avoid_outer J.outer
  rw [hb', ne_eq, Sym2.eq_iff] at hbt
  rw [hs', ne_eq, Sym2.eq_iff] at hst
  have hcv : c ≠ v := by
    simp only [book_sides, mem_insert, mem_singleton, Sym2.eq_iff] at hm hns
    grind only
  refine ⟨hcu, hcv, ?_⟩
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
    rw [book_sides, Sym2.eq_swap (a := c) (b := w), ← hs'] at ht
    exact C.no_two_loose h (C.single_nonbase h.feasible J.left hvc) ht
      (k := s(v, w)) (l := s) (.inl ⟨J.outer, rfl⟩) (.inl ⟨hs, rfl⟩)
  · subst n
    have huc := tip_edge u v c
    have huy := tip_edge u w y
    have huc' : G.Adj u c := triangle_subset_edges G
      ((h.feasible.valid _ J.left).subset (mem_singleton_self _)) huc
    have huy' : G.Adj u y := triangle_subset_edges G
      ((h.feasible.valid _ J.right).subset (mem_singleton_self _)) huy
    have ht := triangle_mem G huc' hnx.symm huy'.symm
    rw [book_sides, Sym2.eq_swap (a := c) (b := y), ← hs'] at ht
    exact X.no_key huc (by rw [ne_eq, Sym2.eq_iff]; grind only)
      (by rw [ne_eq, Sym2.eq_iff]; grind only) (r := s)
      ⟨hs, _, C.single_nonbase h.feasible J.right huy, ht⟩

include J B h hn X hs hst in
theorem outer_clear {d : Sym2 V}
    (A : C.SideBase (tri u v x) s(u, v) s(v, x) a d r) : a ≠ b ∧ r ≠ s := by
  obtain ⟨m, n, z, hk, hb, hr, _⟩ := named_contact B.triangle rfl
  have hc := J.outer_fixed_tip h B hn X hs hst (by simp [hb] : z ∈ _) (by simp [hr])
  have hkm : s(m, n) = s(u, y) ∨ s(m, n) = s(w, y) := hk ▸ B.side
  rw [Sym2.eq_iff, Sym2.eq_iff] at hkm
  simp at hn
  rw [hb, hr]
  exact ⟨A.avoid_base (by intro p hp hq; rw [Sym2.mem_iff] at hp hq; grind only),
    A.avoid_red (by intro p hp hq; rw [Sym2.mem_iff] at hp hq; grind only)⟩

include J B h hn in
theorem inner_drop {d : Sym2 V}
    (A : C.SideBase (tri u v x) s(u, v) s(u, x) a d r)
    (ha : ¬ Retained s(v, w) b s a r) {z : V} (hz : z ∈ b) (hz' : z ∈ s) :
    {s(u, x), a, r} = tri u x z := by
  obtain ⟨i, j, p, he, ha', hr, ht⟩ := named_contact A.triangle rfl
  have hp := A.common_tip h J.left J.right he ha' hr
  have hc := B.side
  obtain ⟨m, n, q, hk, hb, hs', hh⟩ := named_contact B.triangle rfl
  have hq : q = z := by
    rw [hb, Sym2.mem_iff] at hz
    rw [hs', Sym2.mem_iff] at hz'
    have hd := tri_distinct (hh ▸ B.triangle : tri m n q ∈ triangles G)
    grind only
  subst q
  have heq : p = z := by
    by_contra hn'
    have him := A.inner_ne hn
    rw [hk] at hc
    simp only [OffPriority, Sym2.eq_iff] at hc
    simp at hp
    exact ha ⟨him, by rw [hr, hs', ne_eq, Sym2.eq_iff]; grind only,
      by rw [ha', hb, ne_eq, Sym2.eq_iff]; grind only⟩
  rw [ht, heq]
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · rfl
  exact tri_swap _ _ _

end PriorityJoin

def Kept (C : ColorPlan G F) (S : Finset (Sym2 V)) (f e t b s r : Sym2 V) :=
  ∃ a d, C.SideBase S f e a d r ∧ Retained t b s a r

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t) (B : C.SideContact T g k b s)
    (X : C.OtherEmpty S f e) (he : e ∈ S) (hef : e ≠ f) (hs : s ∉ extended G F) (hst : s ≠ t)
include h J B X he hef hs hst

theorem three_keep (H : Three (C.ExteriorOption e)) :
    Two (fun r => C.ExteriorOption e r ∧ C.Kept S f e t b s r) := by
  obtain ⟨u, v, w, x, y, rfl, rfl, rfl, rfl, rfl, hn⟩ := J.shape h.feasible
  apply H.keep_two
  intro r l hr hl hnr hnl
  obtain ⟨a, d, A⟩ := hr.side he hef
  obtain ⟨p, j, P⟩ := hl.side he hef
  have ha : ¬ Retained s(v, w) b s a r := fun hh => hnr ⟨_, _, A, hh⟩
  have hp : ¬ Retained s(v, w) b s p l := fun hh => hnl ⟨_, _, P, hh⟩
  rcases A.contact.side with rfl|rfl
  · obtain ⟨z, hz, hz'⟩ := common_vertex_in_triangle B.triangle
      (by simp : b ∈ _) (by simp : s ∈ _)
    have hh := (J.inner_drop h B hn A ha hz hz').trans (J.inner_drop h B hn P hp hz hz').symm
    exact (C.basic_triangle_iff J.left he A.triangle P.triangle rfl rfl
      P.contact.occupied hr.1).mpr hh
  have h₁ := J.outer_clear h B hn X hs hst A
  have h₂ := J.outer_clear h B hn X hs hst P
  have hr' : r = s(v, w) := by_contra fun hh => ha ⟨hh, h₁.2, h₁.1⟩
  have hl' : l = s(v, w) := by_contra fun hh => hp ⟨hh, h₂.2, h₂.1⟩
  exact hr'.trans hl'.symm

theorem three_vs_base (hinj : C.DistinctInputs) (H : Three (C.ExteriorOption e))
    {l : Sym2 V} (hb : C.Calls b l) : False := by
  obtain ⟨r, m, ⟨hr, a, d, A, ha⟩, ⟨hm, p, q, P, hp⟩, hne⟩ :=
    J.three_keep h B X he hef hs hst H
  exact J.no_two_retained h hinj A P ⟨B.edge, B.other, B.triangle, hb, B.red⟩
    hs hst ha hp (A.apart h hinj P hr.1 hm.1 hne) (.inl hne)

end PriorityJoin
end Tuza.ColorPlan
