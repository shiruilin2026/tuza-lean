import Tuza.RegularBill

/-! # Averaging regular correction costs over the actual enabling law

The conditional mix has the same gain and requests used in the
comparison ledger. Its outcomes and the incoming transfers are
computed from the contacts and the request sets.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2
open Tuza.Credits (Mix Row Outcome)
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans) (Q : X.Orders) (s : X.sites)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

def avgCost : ℝ := ∑ w, P.law w * (X.bill K Q s w : ℝ)
def avgIn : ℝ := ∑ w, P.law w * (X.fees Q s w : ℝ)

structure Price (M : Mix) : Prop where
  degree : 0 < P.p s → M.degree ≤ M.K + 2 * (1 - P.p s)
  correction : X.avgCost K P Q s ≤ 116 - P.p s * M.gain
  incoming : P.p s * M.requests = X.avgIn P Q s

theorem zero_weight (hp : P.p s = 0) (w : X.sites → Bool) (hw : w s = true) :
    P.law w = 0 := by
  have hn (x : X.sites → Bool) : 0 ≤ P.law x * (if x s then 1 else 0) :=
    mul_nonneg (P.law_nonneg _) (by split <;> norm_num)
  have hl := single_le_sum (fun x _ => hn x) (mem_univ w)
  rw [P.marginal,hp,ite_eq_left hw,mul_one] at hl
  exact le_antisymm hl (P.law_nonneg w)

theorem price_zero (hf : IsFeasible (triangles G) F) (hp : P.p s = 0) :
    ∃ M, X.Price K P Q s M := by
  let M : Mix :=
    ⟨.plain,.plain,12,2,0,fun _ => 1,fun _ => ⟨0,0,0,0,0,0⟩,by simp,by simp,fun _ => .noBook⟩
  have hc (w : X.sites → Bool) : P.law w * (X.bill K Q s w : ℝ) = P.law w * 116 ∧
      P.law w * (X.fees Q s w : ℝ) = 0 := by
    cases hw : w s
    · obtain ⟨ha,hb⟩ := X.disabled K Q s w hf hw
      simp [ha,hb]
    simp [X.zero_weight P s hp w hw]
  refine ⟨M,fun h => (h.ne' hp).elim,?_,?_⟩
  · rw [avgCost,sum_congr rfl (fun w _ => (hc w).1),← sum_mul,P.law_total,hp]
    simp
  rw [avgIn,sum_eq_zero (fun w _ => (hc w).2),hp,zero_mul]

def enabledMean (v : (X.sites → Bool) → ℝ) :=
  ∑ w : X.sites → Bool, P.law w * (if w s then 1 else 0) * v w

theorem conditional (hp : 0 < P.p s) (v : (X.sites → Bool) → ℝ) :
    P.p s * (∑ w : X.sites → Bool, P.law w * (if w s then 1 else 0) / P.p s * v w) =
      X.enabledMean P s v := by
  rw [mul_sum,enabledMean]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']

include h hi

theorem price_pos (hp : 0 < P.p s) : ∃ M, X.Price K P Q s M := by
  obtain ⟨e,f,a,b,k,γ,A⟩ := X.rates h hi P hp
  obtain ⟨_,L⟩ := (X.site s).exists_regular h hi
  let o := X.observed Q s e f
  obtain ⟨M,hK,hd,hg,hr⟩ := P.conditional_mix s (X.neighbors s) (X.irreflexive s)
    hp a b k γ o A.table (fun w _ => X.degree_add s h L A.distinct A.shape w)
  refine ⟨M,fun _ => by rw [hd,hK]; exact A.degree,?_,?_⟩
  · rw [hg,X.conditional P s hp (fun w => (o w).gain a b),le_sub_iff_add_le,
      avgCost,enabledMean,← sum_add_distrib]
    have hu : 116 = ∑ w, P.law w * 116 := by rw [← sum_mul,P.law_total,one_mul]
    rw [hu]
    refine sum_le_sum fun w _ => ?_
    cases hw : w s
    · simp [(X.disabled K Q s w h.feasible hw).1]
    rw [ite_eq_left rfl,mul_one,← mul_add]
    exact mul_le_mul_of_nonneg_left (X.enabled K Q h hi A hw).1 (P.law_nonneg _)
  rw [hr,X.conditional P s hp (fun w => (o w).requests),avgIn,enabledMean]
  refine sum_congr rfl fun w _ => ?_
  cases hw : w s
  · simp [(X.disabled K Q s w h.feasible hw).2]
  rw [ite_eq_left rfl,mul_one,(X.enabled K Q h hi A hw).2]

theorem price : ∃ M, X.Price K P Q s M := by
  rcases (P.p_bounds s).1.eq_or_lt with hp|hp
  · exact X.price_zero K P Q s h.feasible hp.symm
  exact X.price_pos K P Q s h hi hp

/-- The local comparison inequality, with the additional quarter unit. -/
theorem per_single :
    X.avgCost K P Q s + 1/4 ≤ 86 + 44 * (1 - P.p s) + X.avgIn P Q s := by
  obtain ⟨M,A⟩ := X.price K P Q s h hi
  rw [← A.incoming]
  exact (add_le_add_left A.correction _).trans
    (M.per_single (P.p_bounds s).1 (P.p_bounds s).2 A.degree)

end
end Tuza.ColorPlan.RegularIndex
