import Tuza.Cut
import Tuza.Occurrences

/-!
# Locality of the basic random cut

Count the actual union of purchased edges. Even when the lists overlap,
membership of a given edge is decided solely by its two endpoint bits.
Thus the cardinality is a sum of integer terms with at most two bits each.
-/

namespace Tuza.Cut
open Finset Sym2 Signs Spread
open scoped BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {O A L R : Finset (Sym2 V)}

/-- The independent signs indexed by the vertices, in a fixed enumeration. -/
def color (x : Cube (Fintype.card V)) (v : V) : Bool := x (Fintype.equivFin V v)

/-- Number of edges actually bought by the random cut. -/
def cost (G : SimpleGraph V) (O A L R : Finset (Sym2 V))
    (x : Cube (Fintype.card V)) : ℝ := (purchase G O A L R (color x)).card

lemma cost_lower (h : Pattern G O A L R) (x : Cube (Fintype.card V)) :
    (coveringNumber G : ℝ) ≤ cost G O A L R x :=
  Nat.cast_le.mpr (covers h (color x)).tau_le

lemma cost_upper (G : SimpleGraph V) (O A L R : Finset (Sym2 V)) :
    2 * (𝔼 x, cost G O A L R x) ≤
      ((O.card + A.card + (A \ O).card + L.card + R.card : ℕ) : ℝ) := by
  have he : (𝔼 x, cost G O A L R x) = 𝔼 y, ((purchase G O A L R y).card : ℝ) :=
    Fintype.expect_equiv ((Fintype.equivFin V).symm.arrowCongr (Equiv.refl Bool)) _ _
      fun _ => rfl
  rw [he]
  have h := mean_bound G O A L R
  rw [le_div_iff₀ (by norm_num), mul_comm] at h
  simp only [Fintype.expect_eq_sum_div_card] at h ⊢
  rw [← Nat.cast_sum] at h
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  rw [← Nat.cast_sum]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h'

omit [Fintype V] in
lemma purchase_subset (G : SimpleGraph V) (O A L R : Finset (Sym2 V)) (x : V → Bool) :
    purchase G O A L R x ⊆ O ∪ A ∪ L ∪ R := by
  intro e he
  have hm := (mem_purchase (purchase_edges G O A L R x he) x).mp he
  simp only [mem_union]
  tauto

lemma purchase_local (G : SimpleGraph V) (O A L R : Finset (Sym2 V))
    (e : Sym2 V) (x y : Cube (Fintype.card V))
    (h : ∀ v ∈ e, color x v = color y v) :
    e ∈ purchase G O A L R (color x) ↔ e ∈ purchase G O A L R (color y) := by
  by_cases hg : e ∈ G.edgeSet
  · have he : same (color x) e = same (color y) e := by
      induction e using Sym2.ind with | h u v =>
      simp [h u (by simp), h v (by simp)]
    rw [mem_purchase hg, mem_purchase hg, he]
  · exact iff_of_false (fun he => hg (purchase_edges G O A L R _ he))
      (fun he => hg (purchase_edges G O A L R _ he))

/-- An integer bill with a simultaneous bound on the number of summands
and on how many bits any summand can inspect. -/
def IntegerBill {m : ℕ} (D : ℕ) (B : ℝ) (f : Cube m → ℝ) : Prop :=
  ∃ (k : ℕ) (s : Fin k → Finset (Fin m)) (g : Fin k → Cube m → ℤ),
    (k : ℝ) ≤ B ∧ (∀ j, (s j).card ≤ D) ∧
    (∀ j x y, (∀ l ∈ s j, x l = y l) → g j x = g j y) ∧
    ∀ x, f x = ∑ j, (g j x : ℝ)

/-- The bound counts list entries, with each distinct edge contributing only
one term to the actual cost. -/
theorem cost_integer {B : ℝ}
    (hb : ((O.card + A.card + L.card + R.card : ℕ) : ℝ) ≤ B) (G : SimpleGraph V) :
    IntegerBill 2 B (cost G O A L R) := by
  let S := O ∪ A ∪ L ∪ R
  let e (i : Fin S.card) : Sym2 V := (S.equivFin.symm i).val
  let s (i : Fin S.card) : Finset (Fin (Fintype.card V)) :=
    {Fintype.equivFin V (e i).out.1, Fintype.equivFin V (e i).out.2}
  let g (i : Fin S.card) (x : Cube (Fintype.card V)) : ℤ :=
    if e i ∈ purchase G O A L R (color x) then 1 else 0
  have hcard : (S.card : ℝ) ≤ B := by
    refine le_trans (Nat.cast_le.mpr ?_) hb
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have hs (i : Fin S.card) : (s i).card ≤ 2 := card_le_two
  have hg (i : Fin S.card) (x y : Cube (Fintype.card V))
      (hxy : ∀ j ∈ s i, x j = y j) : g i x = g i y := by
    have hmem : ∀ v ∈ e i, color x v = color y v := by
      intro v hv
      have hout : s((e i).out.1, (e i).out.2) = e i := Quot.out_eq _
      rw [← hout, Sym2.mem_iff] at hv
      rcases hv with rfl|rfl <;> exact hxy _ (by simp [s])
    unfold g
    simp only [purchase_local G O A L R (e i) x y hmem]
  have hcost (x : Cube (Fintype.card V)) : cost G O A L R x = ∑ i, (g i x : ℝ) := by
    let P := purchase G O A L R (color x)
    have hp : P ⊆ S := purchase_subset G O A L R _
    calc
      _ = ∑ a ∈ S, if a ∈ P then (1 : ℝ) else 0 := by
        rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hp]
        rfl
      _ = ∑ a : S, if a.val ∈ P then (1 : ℝ) else 0 := (sum_coe_sort _ _).symm
      _ = _ := by
        symm
        apply Fintype.sum_equiv S.equivFin.symm
        intro i
        simp [g, e, P]
  exact ⟨S.card,s,g,hcard,hs,hg,hcost⟩

/-- The bound counts list entries, with each distinct edge contributing only
one term to the actual cost. -/
theorem cost_local {B : ℝ}
    (hb : ((O.card + A.card + L.card + R.card : ℕ) : ℝ) ≤ B) (G : SimpleGraph V) :
    LocalSum 2 (cost G O A L R) ∧ LocalTerms 2 B (cost G O A L R) := by
  obtain ⟨n,s,g,hcard,hs,hg,hcost⟩ := cost_integer hb G
  exact ⟨⟨n, s, g, hs, hg, hcost⟩,
    ⟨n, s, fun i x => (g i x : ℝ), hcard, hs,
      fun i x y h => congrArg (Int.cast : ℤ → ℝ) (hg i x y h), hcost⟩⟩

omit [Fintype V] in
/-- Every listed edge with both signs positive is paid, regardless of
any other choices. -/
lemma positive_edge {e : Sym2 V} (he : e ∈ G.edgeSet) (ho : e ∈ O)
    {x : V → Bool} (hx : ∀ v ∈ e, x v = true) :
    e ∈ purchase G O A L R x := by
  refine (mem_purchase he x).mpr (.inr (.inl ⟨ho, ?_⟩))
  induction e using Sym2.ind with | h u v =>
  simp [hx u (by simp), hx v (by simp)]

end
end Tuza.Cut
