import Tuza.Direct20WirePrice

/-! ## Paying for the tests by their actual destination

We count each external contact only once, regardless of the number
of buyers citing that contact. The K fee is paid once per site. At C
the number of distinct reds determines the price of the entire list. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}

namespace Wire
variable (W : Wire X) {a : C.scarceSites}


def total (h : IsOptimal (triangles G) F) (S : Edges V) :=
  ∑ t ∈ W.incoming S, W.charge h t.val

include h

theorem nonneg (S : Edges V) : 0 ≤ W.total h S :=
  sum_nonneg fun t _ => (W.bounds h t.val).1

theorem available {U : Finset W.requests} {q : ℝ} (hu : U ⊆ W.incoming S)
    (hp : ∀ t ∈ U, W.charge h t.val = q) :
    q * U.card ≤ W.total h S := by
  unfold total
  refine le_trans (b := ∑ t ∈ U, W.charge h t.val) ?_ ?_
  swap
  · exact sum_le_sum_of_subset_of_nonneg hu fun t _ _ => (W.bounds h t.val).1
  rw [sum_congr rfl (g := fun _ => q) hp,sum_const,nsmul_eq_mul,mul_comm]

theorem paid_fan (hy : S ∈ X.fanMembers) : 9 * (W.tests S).card ≤ W.total h S := by
  have hsub : W.fanRequests S ⊆ W.incoming S := filter_subset _ _
  have hcard : (W.tests S).card ≤ (W.fanRequests S).card := card_image_le
  refine le_trans (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr hcard)
    (show (0:ℝ) ≤ 9 by norm_num)) (W.available h hsub ?_)
  intro t ht
  have he : X.entry (W.get t).j = S := (W.in_site t).mp (hsub ht)
  rw [charge,W.price_fan h (W.get t) (he.symm ▸ hy),he,ite_eq_left (mem_filter.mp ht).2]
  norm_num [routine]

theorem paid_priority (a : C.scarceSites) :
    (ScarceRate.incoming (W.reds a).card (W.Y.rate a) : ℝ) ≤ W.total h a.val := by
  have hsub : W.addressed a ⊆ W.incoming a.val := filter_subset _ _
  have hcard : (W.reds a).card ≤ (W.addressed a).card := card_image_le
  have hh := (ScarceRate.short_revenue (W.reds a).card (W.Y.rate a)).trans
    (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℚ)).mpr hcard)
      (ScarceRate.short_bounds _ _).1)
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  rw [Rat.cast_mul,Rat.cast_natCast] at hh'
  refine hh'.trans (W.available h hsub ?_)
  intro t ht
  have he : X.entry (W.get t).j = a.val := (W.in_site t).mp (hsub ht)
  rw [charge,W.price_scarce h (W.get t) (a := a) he,ite_eq_left (mem_filter.mp ht).2]
  rfl

theorem paid_K (hk : S ∈ X.shortMembers) :
    (if S ∈ W.prepays then (C.priceK S (W.L.long S) (W.L.short S) : ℝ) else 0) ≤
    (if S ∈ W.pre then (C.priceK S (W.L.long S) (W.L.short S) : ℝ) else 0) +
      W.total h S := by
  by_cases hp : S ∈ W.pre
  · rw [ite_eq_left hp,ite_eq_left (show S ∈ W.prepays from mem_union_left _ hp)]
    exact le_add_of_nonneg_right (W.nonneg h S)
  rw [ite_eq_right hp,zero_add]
  split
  case isFalse => exact W.nonneg h S
  rename_i hs
  obtain ⟨t,ht⟩ := (mem_filter.mp ((mem_union.mp hs).resolve_left hp)).2
  have hm : t ∈ W.incoming S := (mem_filter.mp ht).1
  have he : X.entry (W.get t).j = S := (W.in_site t).mp hm
  refine le_trans ?_ (single_le_sum (f := fun t => W.charge h t.val)
    (fun t _ => (W.bounds h t.val).1) hm)
  rw [charge,W.price_K h (W.get t) (he.symm ▸ hk),he,ite_eq_left (mem_filter.mp ht).2]
  unfold priceK
  split <;> norm_num [routine]

theorem all_sites :
    ∑ S ∈ X.mainGroup, W.total h S ≤ ∑ T ∈ W.U, W.charge h T := by
  have hs : W.requests ⊆ W.U := filter_subset _ _
  have hm : ∀ t ∈ W.requests.attach, W.dest t ∈ X.mainGroup := fun t _ => (W.get t).main
  rw [show (∑ S ∈ X.mainGroup, W.total h S) =
      ∑ t ∈ W.requests.attach, W.charge h t.val from
      sum_fiberwise_of_maps_to (s := W.requests.attach) (t := X.mainGroup)
        (g := W.dest) hm (fun t => W.charge h t.val),sum_attach W.requests (W.charge h)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun T _ _ => (W.bounds h T).1)

theorem combined :
    (W.policy h).price ≤ W.base + ∑ T ∈ W.U, W.charge h T := by
  have h₁ : Disjoint X.fanMembers (C.scarceSites ∪ X.shortMembers) := by
    refine disjoint_left.mpr fun S ha hb => ?_
    rcases mem_union.mp hb with hs|hs
    · exact (mem_sdiff.mp ha).2 hs
    exact disjoint_left.mp X.no_repeat (mem_sdiff.mp ha).1 (mem_sdiff.mp hs).1
  have h₂ : Disjoint C.scarceSites X.shortMembers :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have htotal := W.all_sites h
  rw [mainGroup,sum_union h₁,sum_union h₂] at htotal
  have hy := sum_le_sum (s := X.fanMembers) fun S hs => W.paid_fan h hs
  rw [←mul_sum,←Nat.cast_sum] at hy
  have hk := sum_le_sum (s := X.shortMembers) fun S hs => W.paid_K h hs
  rw [sum_add_distrib] at hk
  have hp := sum_le_sum (s := univ) fun a _ => W.paid_priority h a
  rw [sum_coe_sort C.scarceSites (W.total h)] at hp
  refine (add_le_add (add_le_add hk hy) hp).trans ?_
  refine le_trans ?_ (add_le_add (le_refl W.base) htotal)
  unfold base
  exact le_of_eq (by ring)

theorem reduced {A : Finset C.scarceSites} (ha : (W.policy h).permitted A)
    (F₀ : Finset (Edges V)) (he : F₀.card ≤ A.card) :
    (W.policy h).openPrice A ≤ W.base + ∑ T ∈ W.U \ F₀, W.charge h T := by
  have hh := sum_inter_add_sum_sdiff W.U F₀ (W.charge h)
  have hw := sum_le_sum (s := W.U ∩ F₀) fun t _ => (W.bounds h t).2
  rw [sum_const,nsmul_eq_mul] at hw
  have hg := (Nat.cast_le (α := ℝ)).mpr ((card_le_card (inter_subset_right : W.U ∩ F₀ ⊆ F₀)).trans he)
  linarith only [W.combined h,(W.policy h).openPrice_eq ha,hh,hw,hg]

open Draft19
variable {J : Type*} [Fintype J] {B : Draft19.Batch C J}
    {E : Finset (Edges V)} {N : ∀ i : E, C.TicketSite i.val} {Z : B.Setup h N}

theorem budget (A₀ : Z.Affected W.Y W.reds) :
    (W.policy h).openPrice ((W.policy h).exempt A₀) ≤
    W.base + ∑ T ∈ W.U \ A₀.senders.image B.request, W.charge h T := by
  apply W.reduced h ((W.policy h).approved A₀)
  exact card_image_le.trans ((W.policy h).exempt_count A₀).ge

end Wire
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
