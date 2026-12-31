import Tuza.DirectDuality

/-! # Apply §12 duality to the incidence matrix of the regular choices -/
namespace Tuza.Credits.MatrixLP
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

theorem unit_cover [DecidableEq J] (A : I → Finset J) (c : J → ℝ)
    (hA : ∀ i, (A i).Nonempty) (hc : ∀ j, 0 < c j) :
    ∃ (x : J → ℝ) (z : I → ℝ),
      (∀ j, 0 ≤ x j) ∧ (∀ i, 1 ≤ ∑ j ∈ A i, x j) ∧
      (∀ i, 0 ≤ z i) ∧ (∀ j, (∑ i with j ∈ A i, z i) ≤ c j) ∧
      (∑ j, c j * x j) = ∑ i, z i := by
  let M (i : I) (j : J) : ℝ := if j ∈ A i then 1 else 0
  have hm (i : I) (j : J) : 0 ≤ M i j := by unfold M; split <;> norm_num
  have hr (i : I) : ∃ j, 0 < M i j := by
    obtain ⟨j,hj⟩ := hA i
    exact ⟨j,by simp [M,hj]⟩
  obtain ⟨x,z,⟨hx,hb⟩,⟨hz,hd⟩,he,_,_⟩ :=
    duality M c (fun _ => 1) hm hr hc (fun _ => zero_lt_one)
  refine ⟨x,z,hx,fun i => ?_,hz,fun j => ?_,?_⟩
  · simpa [value,M,ite_mul,← sum_filter] using hb i
  · simpa [value,M,sum_filter,ite_mul] using hd j
  · simpa [value] using he

end Tuza.Credits.MatrixLP
