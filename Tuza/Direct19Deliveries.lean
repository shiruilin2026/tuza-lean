import Tuza.Direct19Short
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {B : Batch C J} {h : IsOptimal (triangles G) F}
    {E : Finset (Edges V)} {P : ∀ i : E, C.TicketSite i.val}
    {T S : Edges V} {p q r : Sym2 V}
namespace Setup
variable {R : B.Setup h P} {X : C.RegularIndex} {K : C.BlockKit}
    {hi : C.DistinctInputs} {Y : C.ScarceTable}
    {Q : C.scarceSites → Finset (Sym2 V)} {U : C.MarkBuy}


open Tickets Tuza.Requests
variable (R : B.Setup h P) (D : Finset J) (N : J → Tuza.Requests.Neighbor)


def discounts := D.filter (fun i => R.tariff i = 43/4)
def forwards := ∑ j ∈ D, (restricted (N j)).transfer

theorem deliveries (hd : D ⊆ B.singlesLeft)
    (hp : ∀ j ∈ D, SinglePartner F (B.single j) (B.request j))
    (hc : ∀ j ∈ D, R.ordinary19 j (N j)) :
    ∃ (W : Picks V → C.MarkBuy) (u : Picks V → C.MarkTally),
      (∀ s, C.MarkBound (W s) (u s) 8 D.card) ∧
      (𝔼 s, C.tallyWeight (u s)) + (forwards D N : ℝ) ≤
        ((∑ j ∈ D, R.tariff j : ℚ) : ℝ) + 38 * (R.discounts D).card ∧
      ∀ s b σ c (K : C.BlockKit) j, j ∈ D →
        (take19 (N j) (B.request j) b s → ¬K.secured b σ c (B.request j) →
          ¬Disjoint (B.request j) (W s b σ c)) ∧
        ∀ k, R.replaced j k → (R.A.row k).required b c →
          ¬K.secured b σ c (R.A.row k).contact → ¬Disjoint (R.A.row k).contact (W s b σ c) := by
  choose W u hw hu hl using fun i : D =>
    R.nonpriority i.val (hd i.property) (hp i i.property) (N i) (hc i i.property)
  refine ⟨fun s => MarkBuy.pack (fun i => W i s),fun s b σ c => ∑ i, u i s b σ c,?_,?_,?_⟩
  · intro s
    simpa using MarkBound.pack (Y := fun i => W i s) (u := fun i => u i s) (fun i => hw i s)
  · have ht := sum_le_sum (s := univ) (fun i _ => hu i)
    rw [sum_add_distrib,sum_add_distrib] at ht
    simp only [C.tally_sum,expect_sum_comm,forwards,Rat.cast_sum]
    have he : 38 * ((R.discounts D).card : ℝ) =
        ∑ j ∈ D, (if R.tariff j = 43/4 then (38:ℝ) else 0) := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    rw [he,←sum_attach D (fun j => (((restricted (N j)).transfer : ℚ) : ℝ)),←sum_attach D (fun j => ((R.tariff j : ℚ) : ℝ)),
      ←sum_attach D (fun j => if R.tariff j = 43/4 then (38 : ℝ) else 0)]
    exact ht
  intro s b σ c K j hj
  have hsub : W ⟨j,hj⟩ s b σ c ⊆ MarkBuy.pack (C := C) (fun i => W i s) b σ c :=
    subset_biUnion_of_mem (fun i => W i s b σ c) (mem_univ (⟨j,hj⟩ : D))
  have hh := hl ⟨j,hj⟩ s b σ c K
  exact ⟨fun ha hn hd => hh.1 ha hn (hd.mono_right hsub),
    fun k hr he hn hd => hh.2 k hr he hn (hd.mono_right hsub)⟩

end Setup
end
end Tuza.ColorPlan.Draft19.Batch
