import Tuza.Draft19Register

/-! ## The §19 transfers cancel against the original §18 tariffs

D records further D′ contacts with no exterior use, including absent
and marked additions. They are kept separate from the exterior D′ batch.
The allowance for any unpaired exterior use that is not matched here
is carried forward unchanged, even at a base with a light user. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
variable {J H : Type*} [Fintype J] [Fintype H]
    {E : Finset (Edges V)} {red : Edges V → Sym2 V}
    (h : IsOptimal (triangles G) F)
    (P : ∀ i : E, C.TicketSite i.val)
    (W : C.TicketSheet H)
    (B : C.PrimeBatch J)
variable (A : ∀ i : E, Front C i.val (red i.val)) (D : Finset (Edges V))
    (N M : E → Tuza.Requests.Neighbor)

def requests := B.singlesLeft.image B.request ∪ D

def unmatched := B.singlesLeft.filter (fun j => ¬∃ i, (A i).requested (B.request j))

theorem distinct_requests : Set.InjOn B.request ↑B.singlesLeft := by
  intro i hi j _ he
  exact by_contra fun hn => (mem_filter.mp hi).2 (B.paired_iff.mpr ⟨j,Ne.symm hn,he.symm⟩)

theorem matched (j : J) (hj : j ∈ B.singlesLeft) : B.request j ∈ requests B D :=
  mem_union_left _ (mem_image_of_mem _ hj)

include h in
theorem cancel (hr : Set.InjOn red ↑E)
    (p : J → ℚ) (ht : ∀ j, p j = 43/4 ∨ p j = 12) :
    (∑ T ∈ requests B D, dueFrom A (requests B D) T) + (∑ j ∈ unmatched B A, p j) ≤
    (∑ j ∈ B.singlesLeft, p j) + (∑ T ∈ D, dueFrom A (requests B D) T) := by
  let f := dueFrom A (requests B D)
  have h₁ : (∑ T ∈ requests B D, f T) ≤ (∑ j ∈ B.singlesLeft, f (B.request j)) +
      ∑ T ∈ D, f T := by
    have hq : (∑ T ∈ B.singlesLeft.image B.request ∪ D, f T) +
        (∑ T ∈ B.singlesLeft.image B.request ∩ D, f T) =
        (∑ T ∈ B.singlesLeft.image B.request, f T) + ∑ T ∈ D, f T := sum_union_inter
    rw [sum_image (distinct_requests B)] at hq
    exact le_trans (le_add_of_nonneg_right (sum_nonneg (s := B.singlesLeft.image B.request ∩ D)
      fun T _ => (no_double_charge A (requests B D) h hr T).1)) hq.le
  have h₂ : (∑ j ∈ B.singlesLeft, f (B.request j)) + (∑ j ∈ unmatched B A, p j) ≤
      ∑ j ∈ B.singlesLeft, p j := by
    rw [unmatched,sum_filter,←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split
    · rename_i hu
      have hz : f (B.request j) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        exact by_contra fun hn => hu ⟨i,(A i).invoice_ne_zero _ hn⟩
      rw [hz,zero_add]
    rw [add_zero]
    refine (no_double_charge A _ h hr _).2.trans ?_
    rcases ht j with he|he
    · exact he.ge
    rw [he]
    norm_num
  unfold f at h₁ h₂
  linarith only [h₁,h₂]

include h in
/-- Long demands always buy on crossing. Keep a separate local count
for each demand even if the same physical edge is bought elsewhere. -/
theorem long_payments :
    ∃ (Y : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound Y u 8 (Fintype.card J) ∧ C.tallyWeight u = 58 * Fintype.card J ∧
      ∀ (K : C.BlockKit) b σ c j T p q, C.Incidence (B.single j) T p q →
        ¬K.secured b σ c T → Disjoint T (Y b σ c) → T = B.request j ∨ T = B.contact j := by
  let Y (i : J) : C.MarkBuy := fun _ _ => longCross (B.long i)
  let u (i : J) : C.MarkTally := fun b σ c => (Y i b σ c).card
  have hl (i : J) : C.MarkBound (Y i) (u i) 8 1 := by
    apply MarkBound.exact_size
    intro σ
    refine ((Cut.Reads.same (B.long i)).by_one _ ?_).mono (by decide)
    intro c t hh
    cases ht : Cut.same t (B.long i) <;> simp [Y,longCross,crossing,hh,ht]
  refine ⟨MarkBuy.pack Y,fun b σ c => ∑ i, u i b σ c,?_,?_,?_⟩
  · simpa using MarkBound.pack (Y := Y) (u := u) hl
  · have hw (i : J) : C.tallyWeight (u i) = 58 := by
      have he := h.feasible.occupied_edges (IsFeasible.single_sub (B.rule i).single (B.rule i).long)
      rw [show C.tallyWeight (u i) = _ from C.tally_exact (Y i)]
      simp [Y,longCross_bill C he]
    rw [C.tally_sum u]
    simp [hw,mul_comm]
  intro K b σ c j T p q I hn hd
  apply ((B.rule j).complete I).resolve_left
  rintro rfl
  have hc : crossing (B.long j) c := (I.unpaid hn).1
  exact disjoint_left.mp hd I.demand_mem
    (mem_biUnion.mpr ⟨j,mem_univ _,by simp [Y,longCross,hc]⟩)

end
end Tuza.ColorPlan.Draft19
