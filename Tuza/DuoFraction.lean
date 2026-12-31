import Tuza.DuoContractOffer

/-! # Coordinating two head offers from the same 72-point draw -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing Offer)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R W : Finset (Sym2 V)} {i j : Fin (singleCount F)}
  {e f g k r s t a b p q d l m n : Sym2 V}
  {o : Offer}
  (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)


namespace RegularIndex
open Tuza.Requests
open Credits (bit)
open scoped Classical
variable (X : C.RegularIndex) (K : C.BlockKit) (P : X.Plans)
  (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable (M : Contract C) {p' q' : ℝ} {U W' : Bool → Edges V → Prop}

def fractionGate (T : Edges V) (d : Bool) (n : ℕ) : Gate (ContactIndex V) :=
  fun b s => b = true ∧ if d then (s T).val < n else ¬(s T).val < 72 - n

theorem fraction_amount (T : Edges V) (d : Bool) {n : ℕ} (hn : n ≤ 72) :
    units (fractionGate T d n) = n := by
  have hy {m : ℕ} (hm : m ≤ 72) : (𝔼 s : Draw (ContactIndex V),bit ((s T).val < m)) = (m:ℚ)/72 :=
    (draw_mean T (fun t => bit (t.val < m))).trans (below hm)
  rw [units,branches (fun b => 𝔼 s,bit (fractionGate T d n b s))]
  cases d
  · simp only [fractionGate,↓reduceIte,Bool.false_eq_true,true_and,false_and,bit_inverse,
      expect_sub_distrib,Fintype.expect_const,hy (Nat.sub_le 72 n),Nat.cast_sub hn]
    norm_num
    ring
  simp only [fractionGate,↓reduceIte,Bool.false_eq_true,true_and,false_and,hy hn,Fintype.expect_const]
  norm_num
  ring

omit [Fintype V] [DecidableEq V] in
theorem fraction_joint (T : Edges V) (d : Bool) (s : Draw (ContactIndex V)) {n m : ℕ}
    (hn : 72 ≤ n + m) : fractionGate T d n true s ∨ fractionGate T (!d) m true s := by
  cases d <;> simp [fractionGate] <;> omega

def assignsFraction (M : Contract C) (i : Fin (singleCount F)) (T : Edges V) (n : ℕ) :=
  ∀ w s c, M i w s true c T ↔ fractionGate T (X.splitSide i T) n true s

include h

theorem joint_commitment {n m : ℕ} (hn : n ≤ 72) (hnm : 72 ≤ n + m)
    (I : C.Incidence (X.entry i) T e k) (hj : j ∈ X.outsiders D) (hji : j ≠ i)
    (ht : ¬Disjoint T (X.entry j)) (hi' : X.assignsFraction M i T n)
    (hj' : X.assignsFraction M j T m) :
    X.DuoCommitment D M i T (n / 4) := by
  refine ⟨fun _ => fractionGate T (X.splitSide i T) n,?_,fun w s c => (hi' w s c).mp,?_⟩
  · rw [Fintype.expect_const,fraction_amount _ _ hn]
    linarith
  intro w s c ha
  refine ⟨j,hj,(hj' w s c).mpr ?_⟩
  rw [X.split_opposite h I ht hji]
  exact (fraction_joint _ _ _ hnm).resolve_left ha

theorem duo_fractions (A : C.DuoDuty (X.entry i) T o) {n m : ℕ} (hn : n ≤ o.units)
    (hnm : 72 ≤ n + m) (I : C.Incidence (X.entry i) T e k)
    (hj : j ∈ X.outsiders D) (hji : j ≠ i) (ht : ¬Disjoint T (X.entry j))
    (hi' : X.assignsFraction M i T n) (hj' : X.assignsFraction M j T m) :
    X.ContractPart K P D L M i (halfRequest T) o.price := by
  refine X.duo_contract_offer h K P D L M A ?_
  obtain ⟨Y,hy,hc,hY⟩ := X.joint_commitment h D M (hn.trans o.policy.valid) hnm I hj hji ht hi' hj'
  exact ⟨Y,hy.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by norm_num)) (by norm_num)),hc,hY⟩

end RegularIndex
end
end Tuza.ColorPlan
