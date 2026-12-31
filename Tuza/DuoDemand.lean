import Tuza.DuoPlan

/-! # Buying one head demand according to its actual exterior contacts -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o u v w x y z : V}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {K : C.BlockKit} {σ : C.B → Fin 3} {c : V → Bool}
    {U : Finset (Edges V)} {P : C.TicketSite S}

open Credits (halfPow)

theorem duo_rate {a b : ℕ} (hab : a ≤ b) : rate a ≤ rate b := by
  unfold rate
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · linarith only [Credits.halfPow_nonneg a]
  linarith only [Credits.halfPow_anti hab]

theorem duo_rate_cap (a : ℕ) : 72 * rate a ≤ 36 := by
  unfold rate
  split <;> linarith only [Credits.halfPow_nonneg a]

theorem duo_purchase (hf : IsFeasible (triangles G) F) (hs : {S} ∈ F) (he : e ∈ S)
    (hu : U ⊆ C.fullTriangles e) :
    ∃ Z : (V → Bool) → Edges V, Cut.Reads 21 Z ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 72 * rate U.card ∧
      ∀ (K : C.BlockKit) σ c T, T ∈ U → ¬K.secured true σ c T → ¬Disjoint T (Z c) := by
  have hb (T : U) : ∃ p ∈ T.val, C.Trial e p := by
    obtain ⟨T, ht⟩ := T
    obtain ⟨ht, p, hp, r, hr, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    exact ⟨p, by simp, hp, r, hr, ht⟩
  choose p hm hp using hb
  let A := univ.image p
  have D : C.Tests e A := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact hp x
  have hA : A.card ≤ U.card := card_image_le.trans (by simp)
  refine ⟨onDemand e A, D.demand_local.mono (by decide), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      ((onDemand_mean D hf (hf.occupied_edges (IsFeasible.single_sub hs he))).trans
        (duo_rate hA)) (by norm_num)
  intro K σ c T ht hn
  have ht' : e ∈ T := by
    obtain ⟨_, _, _, _, _, rfl⟩ := C.mem_fullTriangles.mp (hu ht)
    simp
  have he' : Cut.same c e = false := Bool.eq_false_iff.mpr
    (fun hh => hn ⟨e, ht', .inl ⟨C.single_edge_blue hf hs he, hh⟩⟩)
  have hx : ¬Pass e A c := fun H => hn ⟨_, hm ⟨T, ht⟩, .inl
    ⟨(hp ⟨T, ht⟩).blue, H.2 _ (mem_image_of_mem _ (mem_univ _))⟩⟩
  exact not_disjoint_iff.mpr ⟨e, ht', by simp [onDemand, he', hx]⟩

namespace ShortDuo
variable (D : C.ShortDuo S e f g r s)
include D

theorem gap_free : ¬ C.HasBasicSpoke g := by
  rintro ⟨T, B⟩
  exact notMem_empty T (D.gap ▸ B.basic)

theorem duo_old (hf : IsFeasible (triangles G) F)
    (I : C.Incidence S T e k) (hn : ¬K.secured true σ c T)
    (A : C.Primary e p r) :
    T = {e, p, r} ∨ T ∈ C.exteriorBases e :=
  (I.at_outer hf hn).1.imp (fun hb => A.singleton D.count_first (I.basic hb)) I.option

theorem duo_gap (hf : IsFeasible (triangles G) F)
    (I : C.Incidence S T g k) (hn : ¬K.secured true σ c T) : T ∈ C.exteriorBases g :=
  I.option ((I.at_outer hf hn).1.resolve_left D.no_third)

theorem duo_right (hf : IsFeasible (triangles G) F)
    (I : C.Incidence S T f k) (hn : ¬K.secured true σ c T)
    (A : C.Primary f p s) (hc : (C.exteriorBases f).card = 0) :
    T = {f, p, s} :=
  (D.swap.duo_old hf I hn A).resolve_right fun ht =>
    notMem_empty T (card_eq_zero.mp hc ▸ ht)

theorem duo_head (hf : IsFeasible (triangles G) F) :
    ∃ Z : (V → Bool) → Edges V, Cut.Reads 21 Z ∧
      72 * (𝔼 c, ((Z c).card : ℚ)) ≤ 72 * rate (1 + (C.exteriorBases e).card) ∧
      ∀ (K : C.BlockKit) σ c T k, C.Incidence S T e k → ¬K.secured true σ c T →
        ¬Disjoint T (Z c) := by
  have hu : C.basicTriangles e ∪ C.exteriorBases e ⊆ C.fullTriangles e :=
    union_subset (C.basic_sub_full _) (fun _ ht => base_sub_full hf C _ (mem_exteriorBases.mp ht).1)
  obtain ⟨Z, hl, hp, hh⟩ := duo_purchase hf D.single D.left hu
  refine ⟨Z, hl, hp.trans (mul_le_mul_of_nonneg_left (duo_rate ?_) (by norm_num)), ?_⟩
  · simpa only [D.count_first] using card_union_le (C.basicTriangles e) (C.exteriorBases e)
  intro K σ c T k I hn
  exact hh K σ c T (mem_union.mpr ((I.at_outer hf hn).1.imp I.basic I.option)) hn

end ShortDuo
end
end Tuza.ColorPlan
