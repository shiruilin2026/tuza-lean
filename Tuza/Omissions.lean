import Tuza.CreditsRepairs
import Tuza.Refinements

/-!
# An unconditional omission estimate using seven edges per unit of deficit

Expose the rows directly from the graph. This does not assume that they
have the special structure needed for the full-cut prices.
-/
namespace Tuza
open Finset Sym2 Credits
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)}

theorem Repairs.with_residual (R : Repairs G F) (h : IsOptimal (triangles G) F)
    {k : ℕ} (hsize : tau (residual (triangles G) F (books F)) ≤ k) :
    coveringNumber G + 2 * (books F).card + R.omitEdges.card ≤
      3 * F.card + (supplement G F).card + k + R.buy.card := by
  have h3 := triangles_triple G
  have ht : TripleSystem (residual (triangles G) F (books F)) :=
    fun T hm => h3 _ (mem_residual.mp hm).1
  obtain ⟨C,hC,hc⟩ := ht.exists_cover
  let D := ((core F \ R.omitEdges) ∪ supplement G F) ∪ R.buy ∪ C
  have coverD : IsCover (triangles G) D := by
    intro T hT
    rw [← not_disjoint_iff]
    intro hmiss
    simp only [D,disjoint_union_right] at hmiss
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hmiss
    have hcore : Disjoint T (core F) :=
      by_contra fun hnc => R.exposed T hT hnc h₁ h₂ h₃
    obtain ⟨e,he,he'⟩ := hC T (h.missed_mem_residual hT (disjoint_union_right.mpr ⟨hcore,h₂⟩))
    exact disjoint_left.mp h₄ he he'
  have hcore := h.feasible.card_core h3
  have hsub := card_sdiff_add_card_eq_card R.sub
  have hu := card_union_le (core F \ R.omitEdges) (supplement G F)
  have hv := card_union_le ((core F \ R.omitEdges) ∪ supplement G F) R.buy
  have hw := card_union_le (((core F \ R.omitEdges) ∪ supplement G F) ∪ R.buy) C
  have hd : coveringNumber G ≤ D.card := coverD.tau_le
  unfold D at hd
  omega

/-- Net deterministic omissions may be combined with the unconditional
seven-edge theorem. -/
theorem Repairs.seven (R : Repairs G F) (h : IsOptimal (triangles G) F) :
    coveringNumber G + 2 * (books F).card + R.omitEdges.card ≤
      3 * F.card + (supplement G F).card + 7 * (packingNumber G - F.card) + R.buy.card :=
  R.with_residual h (h.tau_residual_seven (filter_subset _ _))

theorem Repairs.combined (R : Repairs G F) (h : IsOptimal (triangles G) F) :
    3 * (coveringNumber G : ℝ) + remaining G F +
      2 * basicGain G F + (R.omitEdges.card - (R.buy.card : ℝ)) ≤
        8 * (packingNumber G : ℝ) := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have hs := h.feasible.supplement_card
  have hd := R.seven h
  have hsum : coveringNumber G + (5 * F.card + (books F).card) +
      remaining G F + R.omitEdges.card ≤ 8 * packingNumber G + R.buy.card := by
    unfold remaining
    omega
  have hh := (Nat.cast_le (α := ℝ)).mpr hsum
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh,h.basic_cut_gain]

/-- For an arbitrary list of candidate omissions, the linear program has
an attained dual, and its rounded primal gives the following graph bound.
The two additional edges of each row are read from that very triangle. -/
theorem IsOptimal.omission_bound {s : ℕ} {U : Finset (Fin s)}
    (h : IsOptimal (triangles G) F) (unused : U → Sym2 V)
    (hinj : Function.Injective unused) (ho : ∀ i, unused i ∈ core F) :
    let T := exposedRows G F unused
    ∃ (a : T → U) (b c : T → Sym2 V) (P : RegularPlan a b c),
      (∀ r : T, r.val = {unused (a r), b r, c r}) ∧
      3 * (coveringNumber G : ℝ) + remaining G F + 2 * basicGain G F +
        (∑ i, (1 - P.p i)) ≤ 8 * (packingNumber G : ℝ) := by
  obtain ⟨a,b,c,L,_,hom,hbu,he,⟨P⟩⟩ := regular_repairs (G := G) unused hinj ho
  refine ⟨a,b,c,P,he,?_⟩
  have hn := L.net P
  rw [hom,hbu,card_empty,Nat.cast_zero,sub_self,add_zero] at hn
  have hs : (∑ i, (1 - P.p i)) ≤ (P.omitted.card : ℝ) - P.bought.card := P.saving
  exact (add_le_add le_rfl (hs.trans hn)).trans ((L.repairs P).combined h)

end
end Tuza
