import Tuza.Covers
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! §1. Graph vertices are arbitrary. Each edge is an unordered pair. Repeated
orientations of a triangle define a single element of the packing space. -/
namespace Tuza
open Sym2
variable {V : Type*} [DecidableEq V]

def tri (x y z : V) : Finset (Sym2 V) := {s(x,y), s(y,z), s(z,x)}

variable [Fintype V] (G : SimpleGraph V)

noncomputable def triangles : Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter fun T =>
    ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ T = tri x y z

theorem mem_triangles {T} : T ∈ triangles G ↔
    ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ T = tri x y z := by
  classical
  simp [triangles]

theorem triangle_mem {x y z : V} (h : G.Adj x y) (k : G.Adj y z) (l : G.Adj z x) :
    tri x y z ∈ triangles G := (mem_triangles G).mpr ⟨x, y, z, h, k, l, rfl⟩

theorem triangles_triple : TripleSystem (triangles G) := by
  intro T hT
  obtain ⟨x,y,z,h,k,l,rfl⟩ := (mem_triangles G).mp hT
  simp [tri, Finset.card_insert_of_notMem, h.ne, k.ne, l.ne,
    h.ne.symm, l.ne.symm]

theorem triangle_subset_edges {T} (h : T ∈ triangles G) {e} (he : e ∈ T) :
    e ∈ G.edgeSet := by
  obtain ⟨x,y,z,a,b,c,rfl⟩ := (mem_triangles G).mp h
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

/-- The mathematical parameters in the manuscript. -/
noncomputable def packingNumber : ℕ := nu (triangles G)
noncomputable def coveringNumber : ℕ := tau (triangles G)

def TriangleCover (C : Finset (Sym2 V)) : Prop :=
  (C : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      s(x,y) ∈ C ∨ s(y,z) ∈ C ∨ s(z,x) ∈ C

theorem isCover_iff (C : Finset (Sym2 V)) :
    IsCover (triangles G) C ↔ ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x →
      s(x,y) ∈ C ∨ s(y,z) ∈ C ∨ s(z,x) ∈ C := by
  constructor
  · intro h x y z a b c
    obtain ⟨e, he, hC⟩ := h _ (triangle_mem G a b c)
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [hC]
  · intro h T ht
    obtain ⟨x,y,z,a,b,c,rfl⟩ := (mem_triangles G).mp ht
    rcases h x y z a b c with hg | hg | hg
    · exact ⟨_, by simp [tri], hg⟩
    · exact ⟨_, by simp [tri], hg⟩
    · exact ⟨_, by simp [tri], hg⟩

theorem coveringNumber_le_iff (k : ℕ) :
    coveringNumber G ≤ k ↔ ∃ C, TriangleCover G C ∧ C.card ≤ k := by
  classical
  constructor
  · intro h
    obtain ⟨C,hC,hsize⟩ := (triangles_triple G).exists_cover
    refine ⟨C.filter (· ∈ G.edgeSet), ⟨fun _ he => (Finset.mem_filter.mp he).2,
      (isCover_iff G _).mp ?_⟩,
      (Finset.card_filter_le _ _).trans (hsize.le.trans h)⟩
    intro T ht
    obtain ⟨e,he,hc⟩ := hC _ ht
    exact ⟨e, he, Finset.mem_filter.mpr ⟨hc, triangle_subset_edges G ht he⟩⟩
  · rintro ⟨C,hC,h⟩
    exact ((isCover_iff G C).mpr hC.2).tau_le.trans h

theorem le_packingNumber_iff (k : ℕ) :
    k ≤ packingNumber G ↔
      ∃ P, IsPacking (triangles G) P ∧ k ≤ P.card := by
  obtain ⟨P, hp, e⟩ := exists_packing (triangles G)
  exact ⟨fun hk => ⟨P, hp, hk.trans e.ge⟩, fun ⟨_, h, le⟩ => le.trans h.card_le⟩

theorem elementary_bounds :
    packingNumber G ≤ coveringNumber G ∧ coveringNumber G ≤ 3 * packingNumber G :=
  ⟨(triangles_triple G).nu_le_tau, (triangles_triple G).tau_le_three_nu⟩

/-- Theorem 1.1 as a proposition, with no assumed proof. -/
def Bound49 : Prop := 20 * coveringNumber G ≤ 49 * packingNumber G

end Tuza
