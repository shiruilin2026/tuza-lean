import Tuza.Branch

/-!
# The red and input requests in an admissible choice (§3.2)

At most one selected red edge lies in each block. A block that receives
both inputs receives no red edge. An input cannot be opposite a red edge
in a block, since its opposite is the other input from the same side.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T : Finset (Sym2 V)} {s₀ : S} {t₀ : T}
  {p : S → Finset (Sym2 V)} {q : T → Finset (Sym2 V)}
  {κ f r d : S → Sym2 V} {ℓ g a e : T → Sym2 V}
  {b : PageGroup (Sym2 V)} {i : S} {j : T}

theorem Calls.not_red {x z : Sym2 V} (hc : C.Calls x z)
    (h : IsFeasible (triangles G) F) : ¬ C.Red z := by
  intro hred
  have hfree := C.calls_free h hc
  obtain ⟨u,hu,_,hcl⟩ := hc
  exact C.red_external h hred (mem_union_right _ (mem_sdiff.mpr
    ⟨mem_biUnion.mpr ⟨u,C.ordinary hu,hcl⟩,hfree⟩))

theorem Branch.mate (A : C.Branch S s₀ p κ f r d) (h : IsFeasible (triangles G) F)
    (hi : i ≠ s₀) : ∃ l ≠ s₀, i ≠ l ∧ C.Paired (d i) (d l) := by
  have hcard : (univ : Finset S).card = 3 := by
    rw [card_univ,Fintype.card_coe]
    exact triangles_triple G _ ((h.valid _ A.single).subset (mem_singleton_self S))
  have hns : ¬ (univ : Finset S) ⊆ {s₀,i} := by
    intro hs
    have := (card_le_card hs).trans card_le_two
    omega
  obtain ⟨l,_,hl⟩ := not_subset.mp hns
  simp only [mem_insert,mem_singleton,not_or] at hl
  exact ⟨l,hl.1,(Ne.symm hl.2),(A.paired i hi l hl.1 (Ne.symm hl.2)).1⟩

theorem Branch.not_opposite_red (A : C.Branch S s₀ p κ f r d)
    (h : IsFeasible (triangles G) F) (hi : i ≠ s₀) (hb : b ∈ books F)
    (hd : d i ∈ C.zone b) {z : Sym2 V} (hz : z ∈ C.zone b) (hr : C.Red z) :
    ¬ Apart (d i) z := by
  intro hap
  obtain ⟨l,hl,_,hp⟩ := A.mate h hi
  have heq := hp.unique h (show C.Paired (d i) z from ⟨hap,b,hb,hd,hz⟩)
  exact (A.calls _ hl).not_red h (heq.symm ▸ hr)

theorem Branch.target_no_red (A : C.Branch S s₀ p κ f r d)
    (h : IsOptimal (triangles G) F) (hi : i ≠ s₀) (hb : b ∈ C.B)
    (hd : d i ∈ C.zone b) (l : S) : r l ∉ C.zone b := by
  rw [zone,ite_eq_left hb] at hd ⊢
  exact C.split_targets h A.single A.trans A.red A.eq hb (A.calls i hi) hd

private theorem one_red_in_block (h : IsFeasible (triangles G) F)
    (A : C.Branch S s₀ p κ f r d) (Y : C.Branch T t₀ q ℓ g a e)
    (hk : κ s₀ = ℓ t₀) (hi : i ≠ s₀) (hj : j ≠ t₀) (had : κ i ≠ ℓ j)
    (hb : b ∈ C.B) :
    ({r s₀,r i,a j} ∩ C.zone b).card ≤ 1 := by
  have hsi := A.trans.1.ne hi
  have hsj : ℓ j ≠ κ s₀ := fun he => Y.trans.1.ne hj (he.trans hk)
  have hs (hz : r s₀ ∈ C.zone b) : κ s₀ = C.extra b :=
    C.tag_block h hb (by simpa only [zone,ite_eq_left hb] using hz) (A.tag s₀)
  have hri (hz : r i ∈ C.zone b) : κ i = C.extra b :=
    C.tag_block h hb (by simpa only [zone,ite_eq_left hb] using hz) (A.tag i)
  have hrj (hz : a j ∈ C.zone b) : ℓ j = C.extra b :=
    C.tag_block h hb (by simpa only [zone,ite_eq_left hb] using hz) (Y.tag j)
  refine card_le_one.mpr ?_
  intro z hz z' hz'
  simp only [mem_inter,mem_insert,mem_singleton] at hz hz'
  grind only

/-- Every block in the simultaneous exchange has at most one red request
and at most two requests altogether. Any two requests share a vertex. -/
theorem red_requests (h : IsOptimal (triangles G) F)
    (A : C.Branch S s₀ p κ f r d) (Y : C.Branch T t₀ q ℓ g a e)
    (hk : κ s₀ = ℓ t₀) (hi : i ≠ s₀) (hj : j ≠ t₀) (had : κ i ≠ ℓ j)
    (hcross : ∀ b ∈ books F, d i ∈ C.zone b → e j ∈ C.zone b → ¬ Apart (d i) (e j)) :
    let R : Finset (Sym2 V) := {r s₀,r i,a j}
    let X : Finset (Sym2 V) := {d i,e j}
    ∀ b ∈ C.B, (R ∩ C.zone b).card ≤ 1 ∧ ((R ∪ X) ∩ C.zone b).card ≤ 2 ∧
      ∀ z ∈ (R ∪ X) ∩ C.zone b, ∀ z' ∈ (R ∪ X) ∩ C.zone b,
        z ≠ z' → ¬ Apart z z' := by
  intro R X b hb
  have hbook := C.sub hb
  have hone : (R ∩ C.zone b).card ≤ 1 := one_red_in_block h.feasible A Y hk hi hj had hb
  have hred {z} (hz : z ∈ R) : C.Red z := by
    simp only [R,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact A.red s₀
    · exact A.red i
    · exact Y.red j
  have hboth (hd : d i ∈ C.zone b) (he : e j ∈ C.zone b) :
      Disjoint R (C.zone b) := by
    refine disjoint_left.mpr fun z hz => ?_
    simp only [R,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact A.target_no_red h hi hb hd s₀
    · exact A.target_no_red h hi hb hd i
    · exact Y.target_no_red h hj hb he j
  have htwo : ((R ∪ X) ∩ C.zone b).card ≤ 2 := by
    rw [union_inter_distrib_right]
    by_cases hboth' : d i ∈ C.zone b ∧ e j ∈ C.zone b
    · rw [disjoint_iff_inter_eq_empty.mp (hboth hboth'.1 hboth'.2),empty_union]
      exact (card_le_card inter_subset_left).trans card_le_two
    have hx : (X ∩ C.zone b).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro z hz z' hz'
      simp only [X,mem_inter,mem_insert,mem_singleton] at hz hz'
      grind only
    exact (card_union_le _ _).trans (Nat.add_le_add hone hx)
  have hmix {z z'} (hz : z ∈ X) (hbz : z ∈ C.zone b)
      (hz' : z' ∈ R) (hbz' : z' ∈ C.zone b) : ¬ Apart z z' := by
    rcases mem_insert.mp hz with rfl|hz
    · exact A.not_opposite_red h.feasible hi hbook hbz hbz' (hred hz')
    obtain rfl := mem_singleton.mp hz
    exact Y.not_opposite_red h.feasible hj hbook hbz hbz' (hred hz')
  refine ⟨hone,htwo,?_⟩
  intro z hz z' hz' hne hap
  obtain ⟨hz,hbz⟩ := mem_inter.mp hz
  obtain ⟨hz',hbz'⟩ := mem_inter.mp hz'
  rcases mem_union.mp hz with hR|hX <;> rcases mem_union.mp hz' with hR'|hX'
  · exact hne (card_le_one.mp hone _ (mem_inter.mpr ⟨hR,hbz⟩) _ (mem_inter.mpr ⟨hR',hbz'⟩))
  · exact hmix hX' hbz' hR hbz hap.symm
  · exact hmix hX hbz hR' hbz' hap
  · simp only [X,mem_insert,mem_singleton] at hX hX'
    rcases hX with rfl|rfl <;> rcases hX' with rfl|rfl
    · exact hne rfl
    · exact hcross _ hbook hbz hbz' hap
    · exact hcross _ hbook hbz' hbz hap.symm
    · exact hne rfl

end Tuza.ColorPlan
