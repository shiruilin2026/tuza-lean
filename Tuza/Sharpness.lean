import Tuza.One

/-! # The extremal example in the introduction -/
namespace Tuza
open Finset Sym2

def K4 : SimpleGraph (Fin 4) := ⊤

private def faces : Finset (Finset (Sym2 (Fin 4))) :=
  {tri 0 1 2, tri 0 1 3, tri 0 2 3, tri 1 2 3}

private lemma list_faces : triangles K4 = faces := by
  ext T
  constructor
  · intro ht
    obtain ⟨a,b,c,hab,hbc,hca,rfl⟩ := (mem_triangles K4).mp ht
    have all : ∀ x y z : Fin 4, x ≠ y → y ≠ z → z ≠ x → tri x y z ∈ faces := by
      decide +kernel
    exact all a b c hab.ne hbc.ne hca.ne
  · intro h
    simp only [faces,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> apply triangle_mem <;> rw [K4,SimpleGraph.top_adj] <;> decide

theorem K4_packing : packingNumber K4 = 1 := by
  unfold packingNumber
  rw [list_faces]
  have low : IsPacking faces {tri 0 1 2} := by simp [IsPacking,faces]
  have hlow := low.card_le
  rw [card_singleton] at hlow
  have hall : ∀ t ∈ faces, ∀ u ∈ faces, ¬Disjoint t u := by decide +kernel
  obtain ⟨P,hp,hc⟩ := exists_packing faces
  have hle : P.card ≤ 1 := card_le_one.mpr fun t ht u hu =>
    by_contra fun ne => hall _ (hp.1 ht) _ (hp.1 hu) (hp.2 ht hu ne)
  omega

theorem K4_covering : coveringNumber K4 = 2 := by
  have hi := exact_small K4 K4_packing.le
  have hl := (elementary_bounds K4).1
  rw [K4_packing] at hi hl
  by_contra hn
  have hc : coveringNumber K4 = 1 := by omega
  obtain ⟨C,hC,he⟩ := (triangles_triple K4).exists_cover
  obtain ⟨e, rfl⟩ := card_eq_one.mp (he.trans hc)
  induction e using Sym2.ind with | h a b =>
  have hall : ∀ x y : Fin 4, ∃ t ∈ faces, s(x,y) ∉ t := by decide +kernel
  obtain ⟨t,ht,hm⟩ := hall a b
  rw [list_faces] at hC
  obtain ⟨d,hd,hde⟩ := hC t ht
  exact hm ((mem_singleton.mp hde) ▸ hd)

/-- Any universal integral comparison has ratio at least two. -/
theorem universal_lower {a b : ℕ}
    (h : ∀ G : SimpleGraph (Fin 4), b * coveringNumber G ≤ a * packingNumber G) :
    2 * b ≤ a := by
  simpa [K4_covering,K4_packing,Nat.mul_comm] using h K4

end Tuza
