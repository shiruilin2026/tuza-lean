import Tuza.PrimeRebateRule

/-! # Counting and serving the sites that supply free heads requests -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests
open Tuza.Credits (Permission)
variable (P : X.Plans)
open Credits (bit)
open Credits.Priority (key wins_pair)
variable (K : C.BlockKit) {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (Y : C.ScarceTable)
    {π : Order V} {ρ : PageDraw V} {w : JointDraw V}


variable (U' : Finset (Fin (singleCount F))) (R' : ∀ i, C.TicketSite (X.entry i))

def primeFans := univ.filter fun i => ∃ f, C.AtY (X.entry i) f

def rebateList : Claim V :=
  fun b c T => X.claimList U' R' b c T ∨ (b = true ∧ C.FreeHead T ∧ C.Contact T)

include h hi

theorem prime_reserve_count :
    C.scarceSites.card + X.primeFans.card + X.sites.card ≤ (X.reserveSites \ X.givers).card := by
  have hs : X.primeFans ⊆ X.reserveSites \ (X.givers ∪ X.sites) := by
    intro i hi'
    obtain ⟨_,f,hy⟩ := mem_filter.mp hi'
    obtain ⟨hr,hg⟩ := mem_sdiff.mp (X.free_site h hi (.inr hy))
    refine mem_sdiff.mpr ⟨hr,fun hu => ?_⟩
    have hu' := (mem_union.mp hu).resolve_left hg
    have R := X.site ⟨i,hu'⟩
    obtain ⟨o,x,y,u,_,_,he,_,A,_⟩ := hy
    exact A.no_unused h hi (he ▸ R.mem) R.unused
  have ht : C.scarceSites ⊆ ((X.reserveSites \ (X.givers ∪ X.sites)) \ X.primeFans).image X.entry := by
    intro S hS
    obtain ⟨i,hI,rfl⟩ := mem_image.mp (X.scarce_reserve_regular_sub hS)
    refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hI,fun hp => ?_⟩,rfl⟩
    obtain ⟨_,f,hy⟩ := mem_filter.mp hp
    obtain ⟨r,W⟩ := y_witness (X.entry_single i) hy
    exact (mem_filter.mp hS).2.1.2.2 _ _ W
  have hp := (card_le_card ht).trans card_image_le
  have hn := card_sdiff_add_card_eq_card hs
  have hq := card_sdiff_add_card_eq_card X.givers_sub
  have hu := card_sdiff_add_card_eq_card (union_subset X.givers_sub X.regular_reserve_sub)
  rw [card_union_of_disjoint (X.regular_givers_disjoint h hi).symm] at hu
  omega

omit hi in
theorem prime_fans_cover :
    ∃ Y : C.MarkBuy, (markBill (C := C) Y : ℝ) ≤ 36 * X.primeFans.card ∧
      ∀ σ c T S f, {S} ∈ F → f ∈ S → C.AtY S f → T ∈ C.basicTriangles f →
        ¬K.secured true σ c T → ¬Disjoint T (Y true σ c) := by
  choose A hA hA' using fun i : X.primeFans => X.free_offer h K i
  let Z := MarkBuy.pack (C := C) A
  refine ⟨Z,?_,?_⟩
  · have hp : markBill (C := C) Z ≤ 36 * X.primeFans.card := by
      refine (MarkBuy.pack_bound (C := C) A).trans
        ((sum_le_sum (fun i _ => hA i)).trans ?_)
      simp [mul_comm]
    exact_mod_cast hp
  intro σ c T S f hs hf H ht hu ha
  obtain ⟨i,rfl⟩ := (X.mem S).mp hs
  let a : X.primeFans := ⟨i,mem_filter.mpr ⟨mem_univ _,f,H⟩⟩
  refine hA' a σ c T f hf (.inr H) ht hu (ha.mono_right ?_)
  exact fun _ hy => mem_biUnion.mpr ⟨a,mem_univ _,hy⟩

include Y in
theorem rebate_batch (H : X.Flat U' R')
    (ho : ∀ i ∈ U', X.entry i ∉ C.scarceSites) :
    ∃ A : Order V → C.MarkBuy,
      (𝔼 π, (markBill (C := C) (A π) : ℝ)) ≤
          116 * C.scarceSites.card + 14 * C.release.card + 36 * X.primeFans.card +
            (∑ i ∈ U', ((R' i).fineFee : ℝ)) ∧
      (∀ π, Honors K (A π) (X.rebateList U' R')) ∧
      (∀ π b σ c, ∀ a : C.scarceSites, ∀ W e k, C.Incidence a.val W e k →
        ¬C.Dispensable a.val W → ¬ K.secured b σ c W → ¬ Disjoint W (A π b σ c)) := by
  choose R hR using Y.rebate_rule h hi K
  let B : WeakBatch K := ⟨C.scarceSites,fun _ hs => (mem_filter.mp hs).2.1.1,
    Y.first,fun _ => allDuty,fun _ => 116,R⟩
  obtain ⟨A,H',hr,hl⟩ := X.stub_sheet h B U' R' H ho
  obtain ⟨Z,hZ,hZ'⟩ := X.prime_fans_cover h K
  refine ⟨fun π b σ c => B.fineShared h A π b σ c ∪ Z b σ c,?_,?_,?_⟩
  · have hb := (Rat.cast_le (K := ℝ)).mpr (B.fine_shared h A hl H')
    have hs : (∑ j : X.Stubs U' R', (A.row (.inl j)).role.rate) = ∑ i ∈ U', (R' i).fee := by
      simp_rw [hr]
      exact X.stub_fee U' R'
    have hs' : (∑ j : X.Stubs U' R', if (A.row (.inl j)).role = .light then (1:ℚ) else 0) =
        ∑ i ∈ U', (R' i).lightCount := by
      simp_rw [hr]
      rw [← sum_coe_sort U' (fun i => (R' i).lightCount)]
      exact Fintype.sum_sigma _
    have hs'' : (∑ j : X.Stubs U' R', if (A.row (.inl j)).role = .heads then (1:ℚ) else 0) =
        ∑ i ∈ U', (R' i).headCount := by
      simp_rw [hr]
      rw [← sum_coe_sort U' (fun i => (R' i).headCount)]
      exact Fintype.sum_sigma _
    have hprice : (∑ i, B.price i) = 116 * (C.scarceSites.card : ℚ) := by
      change (∑ _i : C.scarceSites, (116:ℚ)) = _
      simp [mul_comm]
    rw [hs,hs',hs'',hprice] at hb
    have hm := (Rat.cast_le (K := ℝ)).mpr (expect_le_expect (s := univ) fun π _ =>
      MarkBuy.union_bound (C := C) (B.fineShared h A π) Z)
    rw [expect_add_distrib,Fintype.expect_const,Rat.cast_add] at hm
    have ha (f : Order V → ℚ) : (𝔼 π, (f π : ℝ)) = ((𝔼 π, f π : ℚ) : ℝ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [ha]
    unfold TicketSite.fineFee TicketSite.netFee
    push_cast at hb ⊢
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
    linarith only [hb,hm,hZ]
  · intro π b σ c T hh hn hd
    have ha := hd.mono_right subset_union_left
    rcases hh with (⟨rfl,a,e,k,I,hb⟩|⟨i,hi,j,rfl,hj⟩)|⟨rfl,⟨S,f,hs,hf,hS,ht⟩,hc⟩
    · exact hR a c σ T e k I hb hn (ha.mono_right (Subset.trans
        (subset_biUnion_of_mem (fun j => (R j).tails c σ) (mem_univ a)) subset_union_right))
    · let u : X.Stubs U' R' := ⟨⟨i,hi⟩,j⟩
      have he : A.row (.inl u) = (R' i).request j := hr u
      rw [← he] at ha hj
      exact A.fine_hit A.plain h.feasible H' (.inl u) σ hj
        (ha.mono_right subset_union_left)
    rcases hS with hS|hY
    · obtain ⟨ht',_,_,_,_,he⟩ := C.mem_basicTriangles.mp ht
      obtain ⟨e,k,I⟩ := at_single h.feasible ht' hc hs
        (not_disjoint_iff.mpr ⟨f,by rw [he];simp,hf⟩)
      exact B.fine_head h A hl π σ c ⟨S,hS⟩ I (fun _ _ => trivial) hn ha
    exact hZ' σ c T S f hs hf hY ht hn (hd.mono_right subset_union_right)
  intro π b σ c a W e k I hd hn ha
  cases b
  · exact B.tail_hit c σ a I hd hn ((ha.mono_right subset_union_left).mono_right subset_union_right)
  exact B.fine_head h A hl π σ c a I (fun _ _ => trivial) hn (ha.mono_right subset_union_left)

end
end Tuza.ColorPlan.RegularIndex
