import Tuza.CutLocal
import Tuza.Preliminary
import Tuza.Root
import Tuza.Support

/-!
# Unconditional refinements of the preliminary bound

The basic coloring counts at most six edge indicators per packed triangle,
each depending on at most two bits. Applying the sign test and the spread
estimate directly to this cover gives both improvements without any
additional hypotheses about local bills.
-/

namespace Tuza

open Finset Sym2 Signs Spread
open scoped BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)}

/-- Both savings in the basic cut are available on the same family. -/
def basicGain (G : SimpleGraph V) (F : GroupFamily (Sym2 V)) : ℝ :=
  max (eta 2 * Real.sqrt (packingNumber G)) (rate 2 6 * supportRadius G F)

theorem IsOptimal.basic_lists (h : IsOptimal (triangles G) F) (hn : 0 < packingNumber G) :
    ∃ A L R, Cut.Pattern G (extended G F) A L R ∧ A ⊆ extended G F ∧
      (extended G F).card + A.card + L.card + R.card ≤ 5 * F.card + (books F).card := by
  have hp : 0 < (occupied F).card := by have := h.support_size; omega
  obtain ⟨e, _⟩ := card_pos.mp hp
  obtain ⟨K, extra, hK, hex, hinj, hc⟩ := h.feasible.select_blocks ⟨e.out.1⟩
  obtain ⟨L,R,hlr,hcorr⟩ := h.corrections
  have hsub : bases (F \ K) ⊆ extended G F :=
    fun _ he => mem_union_left _ (in_old_support (bases_subset _ he))
  refine ⟨_, L, R, ?_, hsub, by omega⟩
  intro T ht
  by_cases hd : Disjoint T (bases (F \ K))
  · by_cases hs : T ⊆ extended G F
    · exact .inr (.inl hs)
    obtain ⟨r,hr,hout⟩ := not_subset.mp hs
    obtain ⟨S,hS,e,he,f,hf,hne,heq,hinc⟩ := h.basic_contact hK hex hinj ht hr hout hd
    exact .inr (.inr ⟨e,mem_union_left _ (IsFeasible.single_sub hS he),
      f,mem_union_left _ hf,r,hne,heq,(hcorr S hS e he r hinc).imp_right Or.inr⟩)
  · exact .inl hd

/-- The support has at least `3n+a` edges, and the basic cut already
gives `2t ≤ 5n+a`. Thus buying the entire support gives surplus at least
`n/2`, even before using the combined bound. -/
theorem IsOptimal.basic_support_gap (h : IsOptimal (triangles G) F) :
    2 * coveringNumber G + packingNumber G ≤ 2 * (occupied F).card := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have := h.support_size
  have := h.basic_cut
  omega

private lemma basic_agreement (h : IsOptimal (triangles G) F)
    (A L R : Finset (Sym2 V)) (Y : Finset V) (x : Cube (Fintype.card V))
    (hx : ∀ v, v ∉ Y → Cut.color x v = true) :
    2 * coveringNumber G + packingNumber G ≤
      2 * (Cut.purchase G (extended G F) A L R (Cut.color x)).card +
      2 * (incidentSupport F Y).card := by
  have hsub : occupied F \ incidentSupport F Y ⊆
      Cut.purchase G (extended G F) A L R (Cut.color x) := by
    intro e he
    obtain ⟨heo, hn⟩ := mem_sdiff.mp he
    apply Cut.positive_edge (h.feasible.occupied_edges heo) (mem_union_left _ heo)
    intro v hv
    exact hx v (fun hy => hn (mem_filter.mpr ⟨heo,v,hy,hv⟩))
  have := card_le_card hsub
  have := card_sdiff_add_card_eq_card (show incidentSupport F Y ⊆ occupied F from filter_subset _ _)
  have := h.basic_support_gap
  omega

private lemma basic_root_gain {m : ℕ} {t n : ℕ} {u : Cube m → ℝ}
    (hl : LocalSum 2 u) (hf : ∀ x, (t : ℝ) ≤ u x)
    (hv : (t : ℝ) + (n : ℝ)/2 ≤ u (fun _ => true)) :
    (t : ℝ) + eta 2 * Real.sqrt n ≤ 𝔼 x, u x := by
  have hs := sign_test (fun x => sub_nonneg.mpr (hf x)) (hl.sub_nat t)
  have hg : eta 2 * Real.sqrt n ≤ (𝔼 x, (u x - (t : ℝ))) := by
    calc
      _ = Real.sqrt ((n : ℝ) / 2) / (3 ^ 2 * Real.sqrt (2 ^ 2)) := by
        rw [Real.sqrt_div (by positivity), eta]
        ring
      _ ≤ _ := (div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (show (n : ℝ)/2 ≤ u (fun _ => true) - t by linarith))
          (by positivity : 0 ≤ (3:ℝ)^2 * Real.sqrt (2^2))).trans hs
  rw [expect_sub_distrib, Fintype.expect_const] at hg
  linarith

private lemma basic_spread_gain (h : IsOptimal (triangles G) F)
    (hn : 0 < packingNumber G) (A L R : Finset (Sym2 V))
    (hl : LocalTerms 2 (6 * packingNumber G) (Cut.cost G (extended G F) A L R))
    (hf : ∀ x, (coveringNumber G : ℝ) ≤ Cut.cost G (extended G F) A L R x) :
    (coveringNumber G : ℝ) + rate 2 6 * supportRadius G F ≤
      𝔼 x, Cut.cost G (extended G F) A L R x := by
  obtain ⟨hr, hr', hn'⟩ := h.supportRadius_bounds hn
  apply hl.spread hr (hr'.trans hn') hf
  intro X hX x hx
  let Y := X.image (Fintype.equivFin V).symm
  have hy : Y.card < supportRadius G F := card_image_le.trans_lt hX
  have hv (v : V) (hv : v ∉ Y) : Cut.color x v = true :=
    hx _ (fun hi => hv (mem_image.mpr ⟨_, hi, (Fintype.equivFin V).symm_apply_apply v⟩))
  have hag := basic_agreement h A L R Y x hv
  have hi := incidentSupport_small (G := G) (F := F) hy
  have hval : 4 * coveringNumber G + packingNumber G ≤
      4 * (Cut.purchase G (extended G F) A L R (Cut.color x)).card := by omega
  have hval' : 4 * (coveringNumber G : ℝ) + packingNumber G ≤
      4 * Cut.cost G (extended G F) A L R x := by unfold Cut.cost; exact_mod_cast hval
  linarith only [hval']

/-- Improved basic cut with explicit square-root and support-radius gains. -/
theorem IsOptimal.basic_cut_gain (h : IsOptimal (triangles G) F) :
    2 * ((coveringNumber G : ℝ) + basicGain G F) ≤ 5 * F.card + ((books F).card : ℝ) := by
  by_cases hn : 0 < packingNumber G
  · obtain ⟨A,L,R,hpat,hsub,hc⟩ := h.basic_lists hn
    have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
    have ha : (books F).card ≤ F.card := card_filter_le _ _
    have hb : (extended G F).card + A.card + L.card + R.card ≤ 6 * packingNumber G := by omega
    obtain ⟨hl,ht⟩ := Cut.cost_local
      (show (((extended G F).card + A.card + L.card + R.card : ℕ) : ℝ) ≤
        6 * (packingNumber G : ℝ) by exact_mod_cast hb) G
    have hf := Cut.cost_lower hpat
    have hag := basic_agreement h A L R ∅ (fun _ => true) (fun _ _ => rfl)
    simp only [incidentSupport, notMem_empty, false_and, exists_false, filter_false,
      card_empty, mul_zero, add_zero] at hag
    have hs : 2 * (coveringNumber G : ℝ) + packingNumber G ≤
        2 * Cut.cost G (extended G F) A L R (fun _ => true) := by
      unfold Cut.cost
      exact_mod_cast hag
    have hr := basic_root_gain (n := packingNumber G) hl hf (by linarith only [hs])
    have hd := basic_spread_gain h hn A L R ht hf
    have hg : (coveringNumber G : ℝ) + basicGain G F ≤ 𝔼 x, Cut.cost G (extended G F) A L R x := by
      rw [basicGain, ← max_add_add_left]
      exact max_le hr hd
    have hm := Cut.cost_upper G (extended G F) A L R
    rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, add_zero] at hm
    exact (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)).trans
      (hm.trans (by exact_mod_cast hc))
  · have hr : supportRadius G F = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact supportRadius_le (X := ∅) (by omega)
    simp [basicGain, hr, show packingNumber G = 0 by omega]
    exact_mod_cast h.basic_cut

/-- The original two unspent nonnegative terms are retained in this version. -/
theorem IsOptimal.bound27_combined (h : IsOptimal (triangles G) F) :
    10 * (coveringNumber G : ℝ) + 7 * basicGain G F +
      ((F.card - (books F).card : ℕ) : ℝ) / 2 +
      3 * (((books F).card - (supplement G F).card : ℕ) : ℝ) ≤
      27 * (packingNumber G : ℝ) := by
  have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  have ha : (books F).card ≤ F.card := card_filter_le _ _
  have hd : (coveringNumber G : ℝ) + 2 * (books F).card ≤
      3 * (F.card : ℝ) + (supplement G F).card + 9 * ((packingNumber G - F.card : ℕ) : ℝ) :=
    by exact_mod_cast h.deterministic_nine
  rw [Nat.cast_sub hp] at hd
  rw [Nat.cast_sub ha, Nat.cast_sub h.feasible.supplement_card]
  linarith only [hd, h.basic_cut_gain]

theorem IsOptimal.bound27_gain (h : IsOptimal (triangles G) F) :
    10 * (coveringNumber G : ℝ) + 7 * basicGain G F ≤ 27 * (packingNumber G : ℝ) :=
  (le_add_of_nonneg_right (by positivity)).trans
    ((le_add_of_nonneg_right (by positivity)).trans h.bound27_combined)

/-- Unconditional square-root saving in the 27/10 estimate. -/
theorem bound27_root (G : SimpleGraph V) :
    10 * (coveringNumber G : ℝ) + 7 * eta 2 * Real.sqrt (packingNumber G) ≤
      27 * (packingNumber G : ℝ) := by
  obtain ⟨F, h⟩ := exists_optimal (triangles G)
  rw [mul_assoc 7]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (by norm_num : (0:ℝ) ≤ 7))) h.bound27_gain

/-- The support radius yields a second unconditional saving. -/
theorem IsOptimal.bound27_spread (h : IsOptimal (triangles G) F) :
    10 * (coveringNumber G : ℝ) + 7 * rate 2 6 * supportRadius G F ≤
      27 * (packingNumber G : ℝ) := by
  rw [mul_assoc 7]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (by norm_num : (0:ℝ) ≤ 7))) h.bound27_gain

/-- All finite simple graphs admit a degree-dependent improvement. -/
theorem bound27_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    (coveringNumber G : ℝ) ≤
      (27 / 10 - 7 * rate 2 6 / (40 * G.maxDegree)) * packingNumber G := by
  obtain ⟨F, h⟩ := exists_optimal (triangles G)
  have hp := h.packing_le_degree
  by_cases hn : 0 < packingNumber G
  · have hdeg : 0 < G.maxDegree := by
      by_contra! hzero
      rw [show G.maxDegree = 0 by omega, mul_zero] at hp
      omega
    have hd : 0 < (G.maxDegree : ℝ) := by exact_mod_cast hdeg
    have hp' : (packingNumber G : ℝ) ≤ 4 * supportRadius G F * (G.maxDegree : ℝ) :=
      by exact_mod_cast hp
    have hs : 7 * rate 2 6 / (40 * G.maxDegree) * packingNumber G ≤
        7 * rate 2 6 * supportRadius G F / 10 := by
      have := rate_pos 2 6
      calc
        _ ≤ 7 * rate 2 6 / (40 * G.maxDegree) *
            (4 * supportRadius G F * (G.maxDegree : ℝ)) := mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = _ := by field_simp; ring
    rw [sub_mul]
    linarith only [hs, h.bound27_spread]
  · have := (elementary_bounds G).2
    simp [show packingNumber G = 0 by omega, show coveringNumber G = 0 by omega]

/-- Strict integer saving whenever the graph has a triangle. -/
theorem bound27_strict (hn : 0 < packingNumber G) :
    10 * coveringNumber G + 1 ≤ 27 * packingNumber G := by
  have hpos : 0 < 7 * eta 2 * Real.sqrt (packingNumber G) :=
    mul_pos (mul_pos (by norm_num) (eta_pos _)) (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have hlt : 10 * (coveringNumber G : ℝ) < 27 * (packingNumber G : ℝ) := by
    linarith only [bound27_root G, hpos]
  exact Nat.succ_le_of_lt (by exact_mod_cast hlt)

end
end Tuza
