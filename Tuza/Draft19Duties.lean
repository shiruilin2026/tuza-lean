import Tuza.Draft19Pre

/-! ## Direct interface to the alternatives in Draft22.Duties

The only D′ incidence still requiring service outside this construction
is an unpaired short request. The cost calculation retains the exact
allowance for each such request on its left side. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}
variable {E : Finset (Edges V)} (P : ∀ i : E, C.TicketSite i.val)
    (hn : ∀ i j, ((P i).request j).role ≠ .prime)
    (ho : ∀ j, B.single j ∉ E)

theorem labels (X : C.RegularIndex) (h : IsOptimal (triangles G) F) :
    Nonempty (B.pairs ↪ Fin (singleCount F)) := by
  choose f hf using fun i => (X.mem _).mp (B.row i).single
  refine ⟨fun T => f (B.ends h T).left,?_⟩
  intro T U he
  have eq : (B.ends h T).left = (B.ends h U).left := B.unique
    ((hf _).symm.trans ((congrArg X.entry he).trans (hf _)))
  exact Subtype.ext ((B.ends h T).fst.symm.trans
    ((congrArg B.request eq).trans (B.ends h U).fst))

namespace Setup
variable {B P h} (R : B.Setup h P) (hi : C.DistinctInputs)

/-- These are precisely the first three alternatives of Draft22.Duties. -/
def handled (Y : C.MarkBuy) (b : Bool) (σ : C.B → Fin 3) (c : V → Bool) (T : Edges V) :=
  R.A.safe (R.A.guard18 h hi) Y b σ c T ∨
    (∃ j, T = (R.A.row j).contact ∧ (R.A.row j).required b c) ∨
    ∃ a, T = (R.assembly.claim a).request

theorem safe_on_single (ho : ∀ j, B.single j ∉ E) (i : J)
    {Y : C.MarkBuy} {b σ c} (ht : e ∈ T) (he : e ∈ Y b σ c) (hs : b = true → e ∈ B.single i) :
    R.A.safe (R.A.guard18 h hi) Y b σ c T := by
  cases b
  · exact not_disjoint_iff.mpr ⟨_,ht,he⟩
  refine ⟨_,ht,he,?_⟩
  rintro (j|⟨j,k⟩) hj hd
  · have hr := hj.1
    rw [R.first,(B.use_spec h j).2.2.1] at hr
    contradiction
  rw [R.other] at hd
  have heq := singleton_injective (h.feasible.owner (B.row i).single (P j).single
    (show e ∈ support {B.single i} by simpa using hs rfl)
    (by rw [←hd]; simpa using (P j).demand k))
  exact (ho i (heq.symm ▸ j.property)).elim

theorem handled_mono {Y Z : C.MarkBuy} {b σ c} (ht : R.handled hi Y b σ c T)
    (he : Y b σ c ⊆ Z b σ c) : R.handled hi Z b σ c T := by
  refine ht.imp_left ?_
  cases b
  · exact fun h hd => h (hd.mono_right he)
  rintro ⟨e,hm,he',hf⟩
  exact ⟨_,hm,he he',hf⟩

theorem prepayments (ho : ∀ j, B.single j ∉ E) :
    ∃ (Z : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound Z u 8 (Fintype.card J) ∧
      C.tallyWeight u + RegularIndex.Draft22.input18 R.assembly +
        ((∑ j ∈ B.singlesLeft, R.tariff j : ℚ) : ℝ) ≤
        86 * Fintype.card J + ((∑ i, (P i).fee : ℚ) : ℝ) ∧
      ∀ (K : C.BlockKit) b σ c j T p q, C.Incidence (B.single j) T p q →
        ¬K.secured b σ c T → R.handled hi Z b σ c T ∨
        (j ∈ B.singlesLeft ∧ T = B.request j) := by
  choose Y hl he hp hc using B.local_buy h
  let u (i : J) : C.MarkTally := fun b σ c => (Y i b σ c).card
  have ht (i : J) : C.MarkBound (Y i) (u i) 8 1 := MarkBound.exact_size (hl i)
  refine ⟨MarkBuy.pack Y,fun b σ c => ∑ i, u i b σ c,?_,?_,?_⟩
  · simpa using MarkBound.pack (Y := Y) (u := u) ht
  · have hb := sum_le_sum (s := univ) (fun i _ => hp i)
    rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter] at hb
    simp only [sum_const,card_univ,nsmul_eq_mul] at hb
    have hw := (Rat.cast_le (K := ℝ)).mpr hb
    simp only [Rat.cast_sum,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_mul] at hw
    rw [C.tally_sum u]
    simp only [u,C.tally_exact]
    linarith only [hw,R.input]
  intro K b σ c j T p q I hm
  by_cases hd : Disjoint T (Y j b σ c)
  · rcases hc j K b σ c T p q I hm hd with rfl|⟨hj,rfl⟩
    · by_cases ht : B.request j ∈ B.pairs
      · exact .inl (.inr (.inr ⟨⟨_,ht⟩,(R.request_eq ⟨_,ht⟩).symm⟩))
      exact .inr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
    let i : B.exposed := ⟨j,hj⟩
    have hs := B.use_spec h i
    refine .inl (.inr (.inl ⟨.inl i,?_,?_⟩))
    · rw [R.first,hs.1]
    rw [R.first]
    rw [show B.contact j = (B.use h i).contact from hs.1.symm] at hm
    exact ⟨(B.use h i).activated h.feasible hm,by simp [hs.2.2.1]⟩
  obtain ⟨e,het,hey⟩ := not_disjoint_iff.mp hd
  exact .inl (.inl (R.safe_on_single hi ho j het
    (mem_biUnion.mpr ⟨j,mem_univ _,hey⟩) (by rintro rfl; exact he j σ c hey)))

end Setup
end Batch
end
end Tuza.ColorPlan.Draft19
