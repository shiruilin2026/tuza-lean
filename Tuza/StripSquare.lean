import Tuza.StripCore
import Tuza.ThickSquare

/-! # The 49/20 bound when no four-clique has a heavy four-cycle -/
namespace Tuza
open Finset Components
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

theorem reduce_without_square (h : ¬ThickSquare G) :
    ∃ H : SimpleGraph V, triangles H ⊆ triangles G ∧ (∀ f d, ¬ExtendedBook H f d) ∧
      packingNumber H ≤ packingNumber G ∧
      coveringNumber G ≤ coveringNumber H + 2 * (packingNumber G - packingNumber H) := by
  obtain ⟨H,hs,hr,hp,hc⟩ := pair_reduction G
  exact ⟨H,hs,fun _ _ he => h (thickSquare_mono hs ((isolate_or_thick he).resolve_right hr)),hp,hc⟩

/-- Every unit of packing removed contributes nine units of slack. -/
theorem without_thick_square_saving (h : ¬ThickSquare G) :
    ∃ H : SimpleGraph V, triangles H ⊆ triangles G ∧ (∀ f d, ¬ExtendedBook H f d) ∧
      packingNumber H ≤ packingNumber G ∧
      20 * coveringNumber G + 16 * deficit (triangles H) + kappa H +
        9 * (packingNumber G - packingNumber H) ≤ 49 * packingNumber G := by
  obtain ⟨H,hs,hr,hp,hc⟩ := reduce_without_square h
  have := no_book_components hr
  exact ⟨H,hs,hr,hp,by omega⟩

theorem without_thick_square (h : ¬ThickSquare G) : Bound49 G := by
  obtain ⟨_,_,_,_,hb⟩ := without_thick_square_saving h
  unfold Bound49
  omega

theorem without_thick_square_strict (h : ¬ThickSquare G) (hp : 0 < packingNumber G) :
    20 * coveringNumber G + 1 ≤ 49 * packingNumber G := by
  obtain ⟨H,_,hr,hn,hc⟩ := reduce_without_square h
  by_cases hh : 0 < packingNumber H
  · have := no_book_strict hr hh
    omega
  have := (elementary_bounds H).2
  omega

theorem component_square_bound
    (h : ∀ J ∈ parts (triangles G), ¬ThickSquare (graphOf J) ∨
        20 * rounded170127 J ≤ 49 * nu J) : Bound49 G := by
  have d := decomposition (triangles G)
  rw [Bound49,coveringNumber,packingNumber,d.tau_sum (triangles_triple G),
    d.nu_sum (triangles_triple G),mul_sum,mul_sum]
  refine sum_le_sum fun J hj => ?_
  rcases h J hj with hn|hn
  · simpa only [Bound49,coveringNumber,packingNumber,component_triangles hj] using
      without_thick_square hn
  exact (Nat.mul_le_mul_left 20 (tau_le_rounded170127 hj)).trans hn

theorem without_thick_square_components (h : ¬ThickSquare G) :
    20 * coveringNumber G + kappa G ≤ 49 * packingNumber G := by
  have d := decomposition (triangles G)
  rw [coveringNumber,packingNumber,d.tau_sum (triangles_triple G),
    d.nu_sum (triangles_triple G),mul_sum,mul_sum]
  have he : kappa G = ∑ _J ∈ parts (triangles G), 1 := by simp [kappa]
  rw [he,←sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  have hn : ¬ThickSquare (graphOf J) :=
    fun hh => h (thickSquare_mono (by rw [component_triangles hj]; exact d.subset hj) hh)
  have hp : 0 < packingNumber (graphOf J) := by
    obtain ⟨t,ht⟩ := d.nonempty J hj
    have hpack : IsPacking J {t} := by simp [IsPacking,ht]
    rw [packingNumber,component_triangles hj]
    exact (show 1 ≤ nu J by simpa using hpack.card_le)
  simpa only [coveringNumber,packingNumber,component_triangles hj] using
    without_thick_square_strict hn hp
end
end Tuza
