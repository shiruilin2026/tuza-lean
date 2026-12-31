import Tuza.Directed
import Tuza.Reduction
import Tuza.EightMatching

/-! # The deterministic cover and the deficit term -/
namespace Tuza
open Finset Sym2 Components
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F B : GroupFamily (Sym2 V)}

theorem IsOptimal.residual_cases (h : IsOptimal (triangles G) F) (hb : B ⊆ books F) :
    ResidualDichotomy (triangles G) F B := by
  apply PageGeometry.dichotomy _ h.feasible (triangles_triple G) hb
  apply h.geometry_of_frames (triangles_triple G) hb
  intro K hk T hn t ht _
  have hs : K ⊆ F := Subset.trans (Subset.trans hk hb) (filter_subset _ _)
  exact h.page_frame hs (fun u hu hc => hn ⟨u,hu,hc⟩) ht

/-- Theorem 11.1 for any subset of the books, including all ordinary books. -/
theorem IsOptimal.residual_six (h : IsOptimal (triangles G) F) (hb : B ⊆ books F) :
    tau (residual (triangles G) F B) ≤ 6 * (packingNumber G - F.card) :=
  h.feasible.tau_residual_six (triangles_triple G) hb (h.residual_cases hb)

/-- No omissions are needed for this deterministic estimate. -/
theorem IsOptimal.deterministic_six (h : IsOptimal (triangles G) F) :
    coveringNumber G + 2 * (books F).card ≤
      3 * F.card + (supplement G F).card + 6 * (packingNumber G - F.card) :=
  h.feasible.deterministic_six (Subset.refl (books F))
    (h.residual_cases (Subset.refl _))
    (fun _ ht hd => (mem_residual.mp (h.missed_mem_residual ht hd)).2.2)

noncomputable def Program.full (P : Program G F) : Comparison (triangles G) F :=
  P.comparison (P.optimal.residual_cases sdiff_subset)

theorem Program.full_deficit (P : Program G F) :
    20 * coveringNumber G + 16 * (packingNumber G - F.card) ≤ 49 * packingNumber G :=
  P.full.deficit (triangles_triple G)

theorem IsOptimal.basic_six (h : IsOptimal (triangles G) F) :
    3 * coveringNumber G + 2 * (packingNumber G - F.card) +
      ((books F).card - (supplement G F).card) ≤ 8 * packingNumber G := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have := h.basic_cut
  have := h.deterministic_six
  have := h.feasible.supplement_card
  omega

theorem IsOptimal.basic_six_closings (h : IsOptimal (triangles G) F) :
    5 * coveringNumber G + 7 * (packingNumber G - F.card) ≤
      13 * packingNumber G + (supplement G F).card := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have := h.basic_cut
  have := h.deterministic_six
  omega

end Tuza
