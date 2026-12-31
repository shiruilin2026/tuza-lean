import Tuza.RegularStars

/-! # Full-coloring block payments at marked book contacts

The matching of each block is uniform on its three opposite pairs.
The quarter of balanced splits used in Section 12 will be proved
separately, conditional on the tests of earlier neighbors.
-/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open Tuza.Credits (bit)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {i : PageGroup (Sym2 V)} {e f : Sym2 V}

theorem uniform_pair {I : Type*} [Fintype I] [DecidableEq I] (i : I) (a : Fin 3) :
    (𝔼 σ : I → Fin 3, bit (σ i = a)) = 1/3 := by
  have he (b : Fin 3) : (𝔼 σ : I → Fin 3, bit (σ i = b)) =
      𝔼 σ : I → Fin 3, bit (σ i = a) := by
    apply Fintype.expect_equiv ((Equiv.refl I).arrowCongr (Equiv.swap b a))
    intro σ
    change bit (σ i = b) = bit (Equiv.swap b a (σ i) = a)
    exact congrArg bit (propext (by
      have hh := (Equiv.swap b a).injective.eq_iff (a := σ i) (b := b)
      rw [Equiv.swap_apply_left] at hh
      exact hh.symm))
  have h := sum_congr (s₁ := univ) rfl (fun b _ => he b)
  rw [← expect_sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have h1 (σ : I → Fin 3) : ∑ b, bit (σ i = b) = 1 := by
    rw [sum_eq_single_of_mem (σ i) (mem_univ _)]
    · exact Credits.bit_yes rfl
    exact fun b _ hne => Credits.bit_no hne.symm
  simp_rw [h1] at h
  rw [Fintype.expect_const,Nat.cast_ofNat] at h
  linarith

structure BlockKit (C : ColorPlan G F) where
  block : C.B → Block V
  edges : ∀ i, (block i).edges = C.zone i.val
  inputs : ∀ i, (block i).inputs = blockInputs G (F \ C.B) i.val

theorem blockKit (C : ColorPlan G F) (h : IsFeasible (triangles G) F) :
    Nonempty C.BlockKit := by
  have hk (i : C.B) : ∃ K : Block V, K.edges = C.zone i.val ∧
      K.inputs = blockInputs G (F \ C.B) i.val := by
    obtain ⟨i,hi⟩ := i
    obtain ⟨hf,hc⟩ := mem_filter.mp (C.sub hi)
    obtain ⟨a,b,c,d,rfl,he,_⟩ := (h.valid _ hf).block_faces hc (C.closes _ hi).1
    refine ⟨⟨a,b,c,d,_⟩,?_,rfl⟩
    change _ = C.zone {tri a b c,tri a b d}
    rw [zone,ite_eq_left hi,he,support_pair]
    ext
    simp only [Block.edges,book_sides,mem_insert,mem_singleton,mem_union]
    tauto
  choose K he hi using hk
  exact ⟨K,he,hi⟩

namespace BlockKit
variable (K : C.BlockKit)

def buy (coin : Bool) (σ : C.B → Fin 3) (c : V → Bool) :=
  univ.biUnion fun i => (K.block i).buy G coin (σ i) c

theorem paid {coin : Bool} (σ : C.B → Fin 3) {c : V → Bool} (j : C.B)
    (he : e ∈ C.zone j.val) (hg : e ∈ G.edgeSet) (hx : Cut.same c e = true)
    (hall : coin = true ∨ (blockInputs G (F \ C.B) j.val).Nonempty ∨
      (Cut.select G c (C.zone j.val) true).card = 2) :
    e ∈ K.buy coin σ c := by
  refine mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
  rw [Block.buy,Block.allEdges,K.edges,K.inputs]
  exact (ite_eq_left (or_assoc.mpr hall)) ▸ paid_mem hg he hx

theorem paid_head (h : IsFeasible (triangles G) F) (σ : C.B → Fin 3) {c : V → Bool}
    (he : e ∈ C.marks) (hx : Cut.same c e = true) : e ∈ K.buy true σ c := by
  obtain ⟨j,hj,hm⟩ := C.inBlock _ he
  have hz : e ∈ C.zone j := by rw [zone,ite_eq_left hj]; exact hm
  exact K.paid σ ⟨j,hj⟩ hz (C.zone_edge h (mem_filter.mp (C.sub hj)).1 hz) hx (.inl rfl)

theorem third (coin : Bool) (j : C.B) {c : V → Bool} (he : e ∈ C.zone j.val)
    (hg : e ∈ G.edgeSet) (hx : Cut.same c e = true) :
    1/3 ≤ 𝔼 σ, bit (e ∈ K.buy coin σ c) := by
  have hm : e ∈ (K.block j).edges := by rw [K.edges]; exact he
  have ho : ∃ a, e ∈ (K.block j).opposite a := by
    simp only [Block.edges,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by simp [Block.opposite]⟩
    · exact ⟨1,by simp [Block.opposite]⟩
    · exact ⟨2,by simp [Block.opposite]⟩
    · exact ⟨2,by simp [Block.opposite]⟩
    · exact ⟨1,by simp [Block.opposite]⟩
    exact ⟨0,by simp [Block.opposite]⟩
  obtain ⟨a,ha⟩ := ho
  rw [← uniform_pair j a]
  apply expect_le_expect
  intro σ _
  apply Credits.bit_le
  intro hs
  refine mem_biUnion.mpr ⟨j,mem_univ _,?_⟩
  rw [Block.buy,hs]
  split
  · exact paid_mem hg hm hx
  exact ha

end BlockKit
end
end Tuza.ColorPlan
