import Tuza.ShortProtection

/-! # Grouped payments including the long crossings and marked additions -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


namespace MarkBuy
variable {ι : Type*} [Fintype ι]

def pack (D : ι → C.MarkBuy) : C.MarkBuy := fun coin σ c => univ.biUnion fun i => D i coin σ c

theorem pack_bound (D : ι → C.MarkBuy) : markBill (C := C) (pack D) ≤ ∑ i, markBill (C := C) (D i) := by
  simp only [markBill,sum_add_distrib,← mul_sum,← expect_sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  all_goals
    apply expect_le_expect
    intro c _
    apply expect_le_expect
    intro σ _
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le

theorem union_bound (D E : C.MarkBuy) :
    markBill (C := C) (fun coin σ c => D coin σ c ∪ E coin σ c) ≤
      markBill (C := C) D + markBill (C := C) E := by
  unfold markBill
  rw [add_add_add_comm (72 * _) (44 * _) (72 * _) (44 * _),
    ← mul_add,← mul_add,← expect_add_distrib,← expect_add_distrib]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  all_goals
    apply expect_le_expect
    intro c _
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro σ _
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (card_union_le _ _)

theorem as_extra (X : C.RegularIndex) (P : X.Plans) (Y : C.MarkBuy) :
    X.outside P (fun _ _ σ b c => Y b σ c) = markBill (C := C) Y := by
  simp only [RegularIndex.outside,Fintype.expect_const,← sum_mul,P.law_total,one_mul]
  rw [expect_add_distrib,← mul_expect,← mul_expect,expect_comm,expect_comm _ _ (fun σ c =>
      ((Y false σ c).card : ℝ))]
  simp [markBill,Fintype.expect_eq_sum_div_card]

end MarkBuy

def longCross (f : Sym2 V) (c : V → Bool) : Finset (Sym2 V) :=
  if crossing f c then {f} else ∅

theorem longCross_bill (C : ColorPlan G F) (hf : f ∈ G.edgeSet) :
    markBill (C := C) (fun _ _ => longCross f) = 58 := by
  have h₁ : (𝔼 c, ((longCross f c).card : ℚ)) = 1/2 := by
    rw [← Cut.edge_half hf false]
    apply expect_congr rfl
    intro c _
    cases hh : Cut.same c f <;> simp [longCross,crossing,hh]
  norm_num [markBill,h₁]

namespace KMember
variable (A : C.KMember S f e m a r i) (K : C.BlockKit)
include A h

theorem grouped_payment {Z : (V → Bool) → Finset (Sym2 V)}
    (hz : ∀ c, act e a c → ¬Disjoint {e,a,r} (Z c)) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 58+11/2 ∧
      ∀ coin σ c T g k, C.Incidence S T g k → ¬K.secured coin σ c T →
        ¬Disjoint T (Z c ∪ Y coin σ c) := by
  obtain ⟨B,hb,hcov⟩ := A.mark_payment h K true
  refine ⟨fun coin σ c => longCross f c ∪ B coin σ c,?_,?_⟩
  · have he := triangle_subset_edges G ((h.feasible.valid _ A.single).subset
      (mem_singleton_self _)) A.first
    refine (MarkBuy.union_bound (C := C) (fun _ _ => longCross f) B).trans ?_
    rw [longCross_bill C he]
    split at hb <;> norm_num at hb <;> linarith
  intro coin σ c T g k H hu hd
  have hg := H.2.2.1
  obtain ⟨ht,_,_,hblue,p,hp,t,hr,_,he⟩ := H
  have hT := C.mem_fullTriangles.mpr ⟨ht,p,hp,t,hr,he⟩
  rw [A.face,mem_insert,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl
  · have hgm : g ∈ T := by rw [he]; simp
    have hc : crossing g c := Bool.eq_false_iff.mpr fun he' => hu ⟨g,hgm,.inl ⟨hblue,he'⟩⟩
    exact disjoint_left.mp hd hgm (mem_union_right _ (mem_union_left _ (by simp [longCross,hc])))
  · apply hcov coin σ c T hT hu (Z c) (hz c) (by simp)
    exact hd.mono_right (union_subset_union (Subset.refl _) subset_union_right)
  rw [A.empty] at hT
  exact notMem_empty _ hT

end KMember

namespace KLabels
variable {D : Finset (Finset (Sym2 V))} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (K : C.BlockKit)
include h

theorem group_payment {x : Sym2 V ⊕ Sym2 V} (hx : 2 ≤ (M.group x).card) :
    ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 86*(M.group x).card ∧
      ∀ coin σ c, ∀ S ∈ M.group x, ∀ T g k, C.Incidence S T g k →
        ¬K.secured coin σ c T → ¬Disjoint T (Y coin σ c) := by
  let Z := ShortStars.purchase (E := L.short) M x
  have aux (S : M.group x) :
      ∃ Y : C.MarkBuy, markBill (C := C) Y ≤ 58+11/2 ∧
        ∀ coin σ c T g k, C.Incidence S.val T g k → ¬K.secured coin σ c T →
          ¬Disjoint T (Z c ∪ Y coin σ c) := by
    obtain ⟨hS,he⟩ := mem_filter.mp S.property
    obtain ⟨m,i,A⟩ := L.valid _ hS
    exact A.grouped_payment h K (Z := Z) (fun c ha => by
      unfold Z
      have hhit := ShortStars.hits M hS ha
      rwa [he] at hhit)
  choose B hb hcov using aux
  refine ⟨fun coin σ c => Z c ∪ MarkBuy.pack (C := C) B coin σ c,?_,?_⟩
  · refine (MarkBuy.union_bound (C := C) (fun _ _ => Z) (MarkBuy.pack B)).trans ?_
    have h₁ := (MarkBuy.pack_bound B).trans (sum_le_sum (s := univ) fun i _ => hb i)
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h₁
    have h₂ := L.stars.group_bill M h.feasible x hx
    simpa only [markBill,Fintype.expect_const] using
      (show 72 * (𝔼 c, ((Z c).card : ℚ)) + 44 * (𝔼 c, ((Z c).card : ℚ)) +
        markBill (C := C) (MarkBuy.pack B) ≤ 86 * (M.group x).card by
          unfold Z; linarith only [h₁,h₂])
  intro coin σ c S hs T g k H hu hd
  exact hcov ⟨S,hs⟩ coin σ c T g k H hu
    (hd.mono_right (union_subset_union (Subset.refl _)
      (subset_biUnion_of_mem (fun i => B i coin σ c) (mem_univ (⟨S,hs⟩ : M.group x)))))

end KLabels
end
end Tuza.ColorPlan
