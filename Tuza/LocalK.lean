import Tuza.LocalShort
import Tuza.ShortIndividual

/-! # Itemized costs for K, with zero mark charge on heads (§§15, 23) -/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

namespace KMember
variable (A : C.KMember S f e m a r i) (K : C.BlockKit)
include A h

open Classical in
theorem local_mark (grouped : Bool) :
    ∃ Y : C.MarkBuy, (∀ σ c, Y true σ c = ∅) ∧
      markBill (C := C) Y ≤ (if C.OriginalShort S f e then 0 else
        if grouped then 11 / 2 else 11 / 3) ∧
      ∀ coin σ c, ∀ T ∈ C.fullTriangles e, ¬K.secured coin σ c T →
        ∀ Z : Finset (Sym2 V),
        (act e a c → ¬Disjoint {e, a, r} Z) →
        (grouped = false → coin = false → act e a c → e ∈ Z) →
        ¬Disjoint T (Z ∪ Y coin σ c) := by
  classical
  have onA {coin σ c} (hu : ¬K.secured coin σ c {e, a, r}) : act e a c :=
    ⟨Bool.eq_false_iff.mpr fun he => hu ⟨e, by simp, .inl
      ⟨C.single_edge_blue h.feasible A.single A.second, he⟩⟩,
     Bool.eq_false_iff.mpr fun ha => hu ⟨a, by simp, .inl ⟨A.ordinary.blue, ha⟩⟩⟩
  rcases A.extra with ⟨ho, he⟩|⟨b, d, s, J, hm, he⟩
  · refine ⟨fun _ _ _ => ∅, fun _ _ => rfl, by simp [markBill, ho], ?_⟩
    intro coin σ c T ht hu Z hZ _
    rw [he, mem_singleton] at ht
    subst T
    simpa using hZ (onA hu)
  have ho : ¬ C.OriginalShort S f e := fun hh =>
    notMem_empty _ (hh.2 e A.second A.diff.symm ▸ J.member)
  let P := fun c => grouped = true ∨ ¬act e a c
  let Y : C.MarkBuy := fun coin σ c => if coin then ∅ else K.payMark e b s P σ c
  refine ⟨Y, fun _ _ => rfl, ?_, ?_⟩
  · simp only [markBill, Y, ↓reduceIte, Bool.false_eq_true, card_empty, Nat.cast_zero,
      Fintype.expect_const, mul_zero, zero_add, ho]
    unfold P
    cases grouped
    · simpa using K.solo_mark h.feasible
        (show C.Trial e a from ⟨A.ordinary.blue, r, .inl A.outer, A.triangle⟩) J hm
    simpa using K.grouped_mark h.feasible J.triangle hm
  intro coin σ c T ht hu Z hZ htail
  rw [he, mem_insert, mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact fun hd => hZ (onA hu) (hd.mono_right subset_union_left)
  have ha : act e b c :=
    ⟨Bool.eq_false_iff.mpr fun he => hu ⟨e, by simp, .inl
      ⟨C.single_edge_blue h.feasible A.single A.second, he⟩⟩,
     Bool.eq_false_iff.mpr fun hb => hu ⟨b, by simp, .inl ⟨J.call.blue h.feasible, hb⟩⟩⟩
  have hn : s ∉ K.buy coin σ c := fun hh => hu ⟨s, by simp, .inr hh⟩
  cases coin
  · refine not_disjoint_iff.mpr ⟨e, by simp, ?_⟩
    by_cases hp : P c
    · exact mem_union_right _ ((K.mark_hits hp ha).resolve_left hn)
    have h₀ : grouped = false := Bool.eq_false_iff.mpr fun hh => hp (.inl hh)
    exact mem_union_left _ (htail h₀ rfl (by_contra fun hn => hp (.inr hn)))
  exact False.elim (hn (K.paid_head h.feasible σ hm (Tuza.Requests.red_same J.triangle c ha)))

theorem local_member {Z : (V → Bool) → Finset (Sym2 V)}
    (hz : ∀ c, act e a c → ¬Disjoint {e, a, r} (Z c)) :
    ∃ Y : C.MarkBuy, (∀ σ, Cut.Reads 2 (Y true σ)) ∧
      markBill (C := C) Y ≤ 58 + 11 / 2 ∧
      ∀ coin σ c T g k, C.Incidence S T g k → ¬K.secured coin σ c T →
        ¬Disjoint T (Z c ∪ Y coin σ c) := by
  obtain ⟨B, hB, hb, hcov⟩ := A.local_mark h K true
  refine ⟨fun coin σ c => longCross f c ∪ B coin σ c, ?_, ?_, ?_⟩
  · intro σ
    classical
    exact (Cut.Reads.same f).by_one _ fun c t hh => by simp [hB, longCross, crossing, hh]; congr 1
  · have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
      (mem_singleton_self _)) A.first
    refine (MarkBuy.union_bound (C := C) (fun _ _ => longCross f) B).trans ?_
    rw [longCross_bill C he]
    split at hb <;> norm_num at hb <;> linarith
  intro coin σ c T g k H hu hd
  have hg := H.2.2.1
  obtain ⟨ht, _, _, hblue, p, hp, t, hr, _, he⟩ := H
  have hT := C.mem_fullTriangles.mpr ⟨ht, p, hp, t, hr, he⟩
  rw [A.face, mem_insert, mem_insert, mem_singleton] at hg
  rcases hg with rfl|rfl|rfl
  · have hgm : g ∈ T := by rw [he]; simp
    have hc : crossing g c := Bool.eq_false_iff.mpr fun he' => hu ⟨g, hgm, .inl ⟨hblue, he'⟩⟩
    exact disjoint_left.mp hd hgm (mem_union_right _ (mem_union_left _ (by simp [longCross, hc])))
  · apply hcov coin σ c T hT hu (Z c) (hz c) (by simp)
    exact hd.mono_right (union_subset_union (Subset.refl _) subset_union_right)
  rw [A.empty] at hT
  exact notMem_empty _ hT

end KMember

namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (K : C.BlockKit)
include h

theorem local_group {x : Sym2 V ⊕ Sym2 V} (hx : 2 ≤ (M.group x).card) :
    ∃ (Z : Cut.Trader V (Sym2 V)) (B : M.group x → C.MarkBuy),
      116 * (𝔼 c, ((Z c).card : ℚ)) + (∑ i, markBill (C := C) (B i)) ≤
        86 * (M.group x).card ∧
      (∀ σ, Cut.Counts 8 (1 + (M.group x).card)
        (fun c => Z c ∪ MarkBuy.pack (C := C) B true σ c)
        (fun c => (Z c).card + ∑ i, ((B i true σ c).card : ℝ))) ∧
      ∀ coin σ c, ∀ S ∈ M.group x, ∀ T g k, C.Incidence S T g k →
        ¬K.secured coin σ c T → ¬Disjoint T (Z c ∪ MarkBuy.pack (C := C) B coin σ c) := by
  let Z := ShortStars.limited (E := L.short) M x
  have aux (S : M.group x) :
      ∃ Y : C.MarkBuy, (∀ σ, Cut.Reads 2 (Y true σ)) ∧
      markBill (C := C) Y ≤ 58 + 11 / 2 ∧
        ∀ coin σ c T g k, C.Incidence S.val T g k → ¬K.secured coin σ c T →
          ¬Disjoint T (Z c ∪ Y coin σ c) := by
    obtain ⟨hS, he⟩ := mem_filter.mp S.property
    obtain ⟨m, i, A⟩ := L.valid _ hS
    exact A.local_member h K (Z := Z) (fun c ha => by
      unfold Z
      have hhit := L.stars.limited_hits M hS ha
      rwa [he] at hhit)
  choose B hB hb hcov using aux
  refine ⟨Z, B, ?_, ?_, ?_⟩
  · have h₁ := sum_le_sum (s := univ) fun i _ => hb i
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm] at h₁
    exact (add_le_add le_rfl h₁).trans (L.stars.limited_cost M h.feasible x hx)
  · intro σ
    have hz : Cut.Reads 8 Z := ShortStars.limited_local M x
    have hh := (Cut.Counts.of_purchase hz).union
      (Cut.Counts.purchases univ (fun i => B i true σ) (fun i _ => (hB i σ).map Finset.card))
    rw [card_univ, Fintype.card_coe] at hh
    exact hh
  intro coin σ c S hs T g k H hu hd
  exact hcov ⟨S, hs⟩ coin σ c T g k H hu
    (hd.mono_right (union_subset_union (Subset.refl _)
      (subset_biUnion_of_mem (fun i => B i coin σ c) (mem_univ (⟨S, hs⟩ : M.group x)))))

end KLabels
namespace KMember
variable (A : C.KMember S f e m a r i) (K : C.BlockKit)
    (X : C.RegularIndex) (P : X.Plans)
include A h hinj

open Classical in
theorem local_individual (pre : Prop) :
    ∃ (Y : PageDraw V → C.MarkBuy) (Q : PageDraw V → X.Orders),
      (∀ π σ, Cut.Reads 9 (Y π true σ)) ∧
      (𝔼 π, ((markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π))) ≤
        86 + (if pre then (C.priceK S f e : ℝ) else 0) ∧
      ∀ π coin σ c T g k, C.Incidence S T g k → ¬K.secured coin σ c T →
        Disjoint T (Y π coin σ c) →
        g = f ∧ coin = true ∧ ¬pre ∧ shortPage i a π ∧ T ∉ C.longObligations f r ∧
        (∃ U b t, C.PriorityJoin S U f b t ∧ T = {f, b, t}) ∧
        ∀ z b t, C.PriorityJoin S (X.single z) f b t → T = {f, b, t} →
          ∀ w, f ∈ (Q π w z b).heads := by
  classical
  obtain ⟨B, hB, hb, hcov⟩ := A.local_mark h K false
  let sel := fun π : PageDraw V => ¬pre ∧ shortPage i a π
  let H : PageDraw V → C.MarkBuy := fun π coin _ => C.shortLong f e a r coin (sel π)
  let Y : PageDraw V → C.MarkBuy := fun π coin σ c => H π coin σ c ∪ B coin σ c
  let Q := fun π => X.shortOrders S f r h.feasible (sel π)
  refine ⟨Y, Q, ?_, ?_, ?_⟩
  · intro π σ
    simpa [Y, H, hB] using A.toShortSpoke.shortLong_local h (sel π)
  · have hh (π) : (markBill (C := C) (Y π) : ℝ) + X.totalOrders P (Q π) ≤
        C.shortBill X P S f e a r h.feasible (sel π) +
        ((if C.OriginalShort S f e then 0 else 11 / 3 : ℚ) : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).mpr
        ((MarkBuy.union_bound (H π) B).trans (add_le_add le_rfl hb))
      simp only [markBill, H, Fintype.expect_const, Bool.false_eq_true, ↓reduceIte,
        Rat.cast_add] at hc
      unfold Y H Q shortBill markBill
      simp only [Rat.cast_add]
      linarith only [hc]
    refine (expect_le_expect (fun π _ => hh π)).trans ?_
    rw [expect_add_distrib, Fintype.expect_const]
    exact A.base_bill h hinj X P pre
  intro π coin σ c T g k Ht hu hd
  have hg := Ht.2.2.1
  obtain ⟨ht, _, _, _, b, hblue, t, hr, _, he⟩ := Ht
  have hT := C.mem_fullTriangles.mpr ⟨ht, b, hblue, t, hr, he⟩
  rw [A.face, mem_insert, mem_insert, mem_singleton] at hg
  have hgf : g = f := by
    rcases hg with hgf|rfl|rfl
    · exact hgf
    · refine False.elim (hcov coin σ c T hT hu (H π coin σ c)
        (shortLong_act c (sel π) coin) ?_ hd)
      intro _ hy ha
      exact mem_union_left _ (by simp [ha, hy])
    rw [A.empty] at hT
    exact False.elim (notMem_empty _ hT)
  subst g
  obtain ⟨hb, hs, hn, hU⟩ := A.toShortSpoke.missed_long h K hT hu
    (show Disjoint T (C.shortLong f e a r coin (sel π) c) from hd.mono_right subset_union_left)
  refine ⟨rfl, hb, hs.1, hs.2, hn, hU, ?_⟩
  intro z b t J he w
  have hz : z ∈ X.nonObligationNeighbors S f r :=
    mem_filter.mpr ⟨mem_univ _, b, t, J.common h.feasible, J.outer, he ▸ hn⟩
  unfold Q RegularIndex.shortOrders RegularIndex.headOrders
  rw [ite_eq_left hs, dite_eq_left ⟨hz, t, J.common h.feasible⟩]
  exact mem_singleton_self _

end KMember
end
end Tuza.ColorPlan
