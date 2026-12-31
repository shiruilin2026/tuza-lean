import Tuza.PartSupport

/-! # Spread estimates on components with a strict integer saving -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

theorem strict_spread170127 (hj : J ∈ parts (triangles G)) (hs : Strict170127 J) :
    ∃ O B, NormalBlocks (graphOf J) O B ∧
      20 * (tau J : ℝ) + 16 * (deficit J : ℝ) +
        spreadConstant 21 11 * supportRadius (graphOf J) (B ∪ O) ≤ 49 * (nu J : ℝ) := by
  obtain ⟨t,ht⟩ := (decomposition (triangles G)).nonempty J hj
  have hp : 0 < packingNumber (graphOf J) := by
    have hpack : IsPacking J {t} := by simp [IsPacking,ht]
    rw [packingNumber,component_triangles hj]
    exact (show 1 ≤ nu J by simpa using hpack.card_le)
  rcases hs with hn|ht'
  · obtain ⟨O,B,N,h⟩ := no_anchor_spread hn hp
    rw [coveringNumber,packingNumber,component_triangles hj] at h
    exact ⟨O,B,N,by linarith only [h]⟩
  obtain ⟨F,h⟩ := exists_optimal (triangles (graphOf J))
  obtain ⟨v,_⟩ := (mem_triangles G).mp ((decomposition (triangles G)).subset hj ht)
  obtain ⟨O,B,N,_⟩ := h.normalized ⟨v⟩
  refine ⟨O,B,N,?_⟩
  obtain ⟨_,ha,hb⟩ := N.optimal.supportRadius_bounds hp
  have hu : (supportRadius (graphOf J) (B ∪ O) : ℝ) ≤ 44 := by
    rw [packingNumber,component_triangles hj] at ha hb
    exact_mod_cast ha.trans (hb.trans (small_strict170127 ht'))
  have hc : spreadConstant 21 11 * 44 ≤ 1 := by
    norm_num [spreadConstant, Spread.rate, Spread.budget, max_def]
  have hm := (Nat.cast_le (α := ℝ)).mpr (component_strict170127 hj (.inr ht'))
  push_cast at hm
  linarith only [hm, hc, mul_le_mul_of_nonneg_left hu (spreadConstant_pos 21 11).le]

theorem parts_spread (O B : PageGroup (Sym2 V) → GroupFamily (Sym2 V))
    (hn : ∀ J ∈ parts (triangles G), NormalBlocks (graphOf J) (O J) (B J))
    (ht : ∀ J ∈ parts (triangles G),
      20 * (tau J : ℝ) + 16 * (deficit J : ℝ) +
        spreadConstant 21 11 * supportRadius (graphOf J) (B J ∪ O J) ≤ 49 * (nu J : ℝ)) :
    20 * (coveringNumber G : ℝ) ≤ 49 * (packingNumber G : ℝ) -
      16 * (deficit (triangles G) : ℝ) -
        spreadConstant 21 11 * supportRadius G
          ((parts (triangles G)).biUnion B ∪ (parts (triangles G)).biUnion O) := by
  have hd := decomposition (triangles G)
  have hs := sum_le_sum ht
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  have hr := (Nat.cast_le (α := ℝ)).mpr (support_parts (G := G) (fun J => B J ∪ O J)
    (fun J hj => (hn J hj).optimal))
  rw [biUnion_union,Nat.cast_sum] at hr
  rw [coveringNumber,packingNumber,hd.tau_sum (triangles_triple G),
    hd.nu_sum (triangles_triple G),hd.deficit_sum (triangles_triple G)]
  push_cast
  linarith only [hs,mul_le_mul_of_nonneg_left hr (spreadConstant_pos 21 11).le]

end
end Tuza

