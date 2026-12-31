import Tuza.LocalMarkCount
import Tuza.LocalComparison

/-! # §§17, 22. Putting the purchases on a common cut

The strong, repeated-fan and reconfigured purchases are made by
`fixed_items`. For the remaining singles a protected contact can be left to
a regular order, or to a different single with the complementary duty.
The latter is a one-step assignment. Passing back is prohibited.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (K : C.BlockKit) (P : X.Plans)


def Protects22 (Q : X.Orders) (A : C.MarkBuy) : Prop :=
  ∀ b σ c, ∀ i ∈ X.further, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → Disjoint T (A b σ c) →
      X.ToRegular i T ∧ X.fulfills i T Q b

/-- The decision to leave a duty at the other end is made before the vertex bits.
The split may depend on the branch and all fixed auxiliary choices. -/
def Complementary22 (Q : X.Orders) (A : C.MarkBuy)
    (pass : Fin (singleCount F) → Bool → Edges V → Prop) : Prop :=
  ∀ b σ c, ∀ i ∈ X.further, ∀ T e k, C.Incidence (X.entry i) T e k →
    ¬ C.Dispensable (X.entry i) T → ¬ K.secured b σ c T → Disjoint T (A b σ c) →
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
      (pass i b T ∧ ∃ j ∈ X.outsideSites, i ≠ j ∧ ¬ pass j b T ∧
        ¬ C.Dispensable (X.entry j) T ∧ ∃ f r, C.Incidence (X.entry j) T f r)

variable {Q : X.Orders} {A : C.MarkBuy}

include h in
theorem complementary22_resolves {pass}
    (ha : X.Complementary22 K Q A pass)
    {D : Bool → (V → Bool) → Edges V} (hd : X.FixedPay D) :
    X.Resolves K Q (fun b σ c => D b c ∪ A b σ c) := by
  intro b σ c i hu T e k I hI hn hdis
  obtain ⟨hD,hA⟩ := disjoint_union_right.mp hdis
  have hi' : i ∈ X.further :=
    by_contra fun he => hd K b σ c i hu he T e k I hI hn hD
  rcases ha b σ c i hi' T e k I hI hn hA with hr|⟨_,j,hj,hne,hpass,hJ,f,r,J⟩
  · exact hr
  have hj' : j ∈ X.further :=
    by_contra fun he => hd K b σ c j hj he T f r J hJ hn hD
  rcases ha b σ c j hj' T f r J hJ hn hA with hr|hp
  · exact False.elim (X.no_partner_regular h J hu hne (X.incident_meets I) hr.1)
  exact False.elim (hpass hp.1)

theorem protects22_complementary (ha : X.Protects22 K Q A) :
    X.Complementary22 K Q A (fun _ _ _ => False) :=
  fun b σ c i hm T e k I hI hn hx => .inl (ha b σ c i hm T e k I hI hn hx)

/-- The deterministic omissions and extra releases are counted on the
same index set as the actual repairs. -/
def extra22 (i : Fin (singleCount F)) : ℝ :=
  (if X.entry i ∈ C.specialSingles then 36 else 0) +
  (if i ∈ X.latentSites then 44 else 0)

include h hi in
theorem extra22_le : (∑ i ∈ X.further, X.extra22 i) ≤ X.extraCredit := by
  refine le_trans (b := ∑ i ∈ X.otherSites, X.extra22 i) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg (show X.further ⊆ X.otherSites from sdiff_subset)
    intro i _ _
    unfold extra22
    split <;> split <;> norm_num
  simp only [extra22, sum_add_distrib]
  exact X.site_allowance h hi

def share22 (i : Fin (singleCount F)) : ℝ := 86 + X.extra22 i

include h hi in
theorem allocated22 :
    X.fixedCost + ((∑ i ∈ X.further, X.share22 i) + 14 * C.release.card) ≤ X.allowance := by
  have hc := X.fixed_count h hi
  simp only [routeGap, sum_sub_distrib, sum_const, nsmul_eq_mul] at hc
  simp only [share22, sum_add_distrib, sum_const, nsmul_eq_mul, allowance]
  linarith only [hc, X.extra22_le h hi, Nat.cast_nonneg (α := ℝ) X.moveSites.card]

include h hi in
theorem outside22 {d : ℕ} {L : ℝ} {a : C.MarkTally} {pass}
    (ha : X.Complementary22 K Q A pass)
    (hl : C.MarkBound A a d (L * packingNumber G)) :
    ∃ (Y : X.Extra) (u : X.Amount),
      X.Accounts Y u ∧ X.Remainder K Q Y ∧ X.ExtraBuys Y ∧
      X.LocalAmount u (max 7 d) ((3 + L) * packingNumber G) ∧
      X.totalCharge P u ≤ X.fixedCost + C.tallyWeight a := by
  obtain ⟨D,v,hd,hr,hv,hp⟩ := X.fixed_items h hi
  let t : C.MarkTally := fun b _ c => if b then v c else (D false c).card
  have hb : C.MarkBound (fun b _ c => D b c) t 7 (3 * packingNumber G) := by
    have hs := X.site_terms h hi
    refine ⟨?_,fun _ => hv.terms.relax le_rfl ?_⟩
    · rintro (_ | _) σ c
      · exact le_rfl
      exact hv.upper c
    linarith only [hs,Nat.cast_nonneg (α := ℝ) X.further.card]
  have hu := hb.union hl
  rw [← add_mul] at hu
  refine ⟨_,_,hu.accounts X, X.pool_rest h hi K (X.complementary22_resolves h K ha hd),
    fun _ _ _ c r he hc => mem_union_left _ (hr c r he hc), hu.local_amount X,?_⟩
  rw [C.tally_total, C.tally_add]
  apply add_le_add_left
  simpa only [tallyWeight,t,Fintype.expect_const,↓reduceIte,Bool.false_eq_true] using hp

end
end Tuza.ColorPlan.RegularIndex
