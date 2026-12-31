import Tuza.Graph
import Mathlib.Tactic.Push

/-! Sharp bound when a packing has size at most one. -/
namespace Tuza
open Sym2
variable {V : Type*} [DecidableEq V]
variable {E : Type*} [DecidableEq E] {H : Finset (Finset E)}

theorem meet_of_nu_one (hn : nu H = 1) {T S} (ht : T ∈ H) (hs : S ∈ H)
    (h3 : TripleSystem H) : ∃ e ∈ T, e ∈ S := by
  have hp : IsPacking H {T} := by simp [IsPacking, ht]
  obtain ⟨e, he, h⟩ := hp.covers_of_max (by simp [hn]) h3 _ hs
  exact ⟨e, by simpa using h, he⟩

theorem endpoint_of_tri {x y z u : V} {e : Sym2 V}
    (he : e ∈ tri x y z) (hu : u ∈ e) : u = x ∨ u = y ∨ u = z := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hu <;> grind

theorem edge_of_endpoints {x y z u v : V} (hu : u = x ∨ u = y ∨ u = z)
    (hv : v = x ∨ v = y ∨ v = z) (hne : u ≠ v) : s(u,v) ∈ tri x y z := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  grind

theorem vertex_forced {a b c x y z : V} (hit : ∃ e ∈ tri a b c, e ∈ tri x y z)
    (miss : s(a,b) ∉ tri x y z) : c = x ∨ c = y ∨ c = z := by
  obtain ⟨e,he,h⟩ := hit
  apply endpoint_of_tri h
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · contradiction
  · simp
  · simp

theorem tri_rotate (a b c : V) : tri a b c = tri b c a := by
  ext
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem tri_swap (a b c : V) : tri a b c = tri b a c := by
  unfold tri
  rw [Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := b) (b := c),
    Sym2.eq_swap (a := c) (b := a)]
  ext
  simp only [Finset.mem_insert, Finset.mem_singleton]
  grind

theorem page_form {a b u v w : V} (hab : s(a,b) ∈ tri u v w) :
    ∃ d, tri u v w = tri a b d := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hab
  rcases hab with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩) | (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨w, rfl⟩
  · exact ⟨w, tri_swap _ _ _⟩
  · exact ⟨u, tri_rotate _ _ _⟩
  · exact ⟨u, (tri_rotate _ _ _).trans (tri_swap _ _ _)⟩
  · exact ⟨v, (tri_rotate _ _ _).symm⟩
  · exact ⟨v, (tri_rotate _ _ _).symm.trans (tri_swap _ _ _)⟩

variable [Fintype V] (G : SimpleGraph V)

/-- A triangle meeting both pages on a common base must use the base or closing. -/
theorem two_pages_force {a b c d : V} (hcd : c ≠ d)
    {T : Finset (Sym2 V)} (ht : T ∈ triangles G)
    (ha : ∃ e ∈ tri a b c, e ∈ T) (hb : ∃ e ∈ tri a b d, e ∈ T) :
    s(a,b) ∈ T ∨ s(c,d) ∈ T := by
  obtain ⟨x,y,z,_,_,_,rfl⟩ := (mem_triangles G).mp ht
  exact or_iff_not_imp_left.mpr fun h =>
    edge_of_endpoints (vertex_forced ha h) (vertex_forced hb h) hcd


theorem one_of_triangle (hn : nu (triangles G) = 1) {a b c : V}
    (ht : tri a b c ∈ triangles G) : coveringNumber G ≤ 2 := by
  have h3 := triangles_triple G
  by_cases h : IsCover (triangles G) {s(b,c), s(c,a)}
  · exact h.tau_le.trans Finset.card_le_two
  unfold IsCover at h
  push Not at h
  obtain ⟨S, hs, him⟩ := h
  obtain ⟨u,v,w,_,_,_,rfl⟩ := (mem_triangles G).mp hs
  obtain ⟨e,he,hS⟩ := meet_of_nu_one hn ht hs h3
  have hab : s(a,b) ∈ tri u v w := by
    have nh := him e hS
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at nh
    grind
  obtain ⟨d, hd⟩ := page_form hab
  rw [hd] at hs him
  have hcd : c ≠ d := by
    intro hc
    subst d
    exact him s(b,c) (by simp [tri]) (by simp)
  have hc : IsCover (triangles G) {s(a,b),s(c,d)} := by
    intro T hT
    rcases two_pages_force G hcd hT (meet_of_nu_one hn ht hT h3)
      (meet_of_nu_one hn hs hT h3) with he | he
    · exact ⟨_, he, by simp⟩
    · exact ⟨_, he, by simp⟩
  exact hc.tau_le.trans Finset.card_le_two

theorem exact_small (hn : packingNumber G ≤ 1) : coveringNumber G ≤ 2 * packingNumber G := by
  by_cases h0 : packingNumber G = 0
  · have h := (elementary_bounds G).2
    omega
  have hn1 : packingNumber G = 1 := by omega
  obtain ⟨P,hP,e⟩ := exists_packing (triangles G)
  obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0 < P.card from by rw [e]; exact Nat.pos_of_ne_zero h0)
  have h := hP.1 hT
  obtain ⟨a,b,c,_,_,_,rfl⟩ := (mem_triangles G).mp h
  rw [hn1, Nat.mul_one]
  exact one_of_triangle G hn1 h

end Tuza
