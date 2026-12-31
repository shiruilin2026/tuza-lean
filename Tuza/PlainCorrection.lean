import Tuza.StrongPayments
import Tuza.RegularFix

/-! # Two choices at each site outside the regular program

The skew common coin still costs at most 116 units for this fallback.
Subsets of the sites can be removed when a cheaper rule is available.
-/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k : Sym2 V} {S T E Q : Finset (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (K : C.BlockKit) (b : Bool) (c : V → Bool) (σ : C.B → Fin 3)

def ordinary (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (i : Fin (singleCount F)) : Single V C.B.card where
  demands := X.entry i
  rel := C.retained (X.entry i)
  kind := C.index C.B.equivFin.symm
  three := triangles_triple G _ ((h.feasible.valid _ (X.entry_single i)).subset
    (mem_singleton_self (X.entry i)))
  unmatched := (ColorPlan.structural h hi).unmatched (X.entry_single i)
  two := fun _ j hj => ColorPlan.two h.feasible (X.entry_single i) rfl C.B.equivFin.symm j hj

theorem ordinary_hit (A : C.Incidence (X.entry i) T e k)
    (hr : C.retained (X.entry i) e k) (hm : ¬ K.secured b σ c T) :
    ¬ Disjoint T ((X.ordinary h hi i).buy G b c) := by
  let D := X.ordinary h hi i
  obtain ⟨ht,_,hed,he,f,hf,r,_,hk,heq⟩ := A
  subst T
  have active {d} (hd : d ∈ ({e,f,r} : Edges V)) (hb : d ∈ C.blue) :
      Cut.same c d = false :=
    Bool.eq_false_iff.mpr (fun hx => hm ⟨_,hd,.inl ⟨hb,hx⟩⟩)
  have hec := active (by simp) he
  have hfc := active (by simp) hf
  have hrc := Trial.red_same ht hec hfc
  have heg := triangle_subset_edges G ht (by simp : e ∈ _)
  have hrg := triangle_subset_edges G ht (by simp : r ∈ _)
  rcases D.choose.hit e hed k hr with hl|hr'
  · exact not_disjoint_iff.mpr ⟨e,by simp,mem_union_left _ (paid_mem heg hl hec)⟩
  have pay {d} (hd : d ∈ ({e,f,r} : Edges V)) (hp : d ∈ D.rightPay G b k c) :
      ¬ Disjoint ({e,f,r} : Edges V) (D.buy G b c) :=
    not_disjoint_iff.mpr ⟨d,hd,mem_union_right _ (mem_biUnion.mpr ⟨k,hr',hp⟩)⟩
  have hx := ColorPlan.tag_index (B := C.B) rfl C.B.equivFin.symm hk
  rw [show C.index C.B.equivFin.symm k = D.kind k from rfl] at hx
  cases hq : D.kind k with
  | none =>
    simp only [hq] at hx
    apply pay (by simp : r ∈ _)
    simp only [Single.rightPay,hq]
    exact paid_mem hrg (mem_singleton.mpr hx) hrc
  | some j =>
    cases b
    · apply pay (by simp : e ∈ _)
      simp only [Single.rightPay,hq,Bool.false_eq_true,↓reduceIte]
      exact paid_mem heg (D.mem_requests.mpr ⟨hed,hr⟩) hec
    simp only [hq] at hx
    let z := C.B.equivFin.symm j
    have hz : r ∈ C.zone z.val := by rw [zone,ite_eq_left z.property]; exact hx
    exact False.elim (hm ⟨r,by simp,.inr (K.paid σ z hz hrg hrc (.inl rfl))⟩)

variable (U : Finset (Fin (singleCount F)))

def ordinaryPay (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (U : Finset (Fin (singleCount F))) (b : Bool) (c : V → Bool) :=
  U.biUnion fun i => (X.ordinary h hi i).buy G b c

theorem ordinary_cost :
    72 * (𝔼 c, ((X.ordinaryPay h hi U true c).card : ℝ)) +
    44 * (𝔼 c, ((X.ordinaryPay h hi U false c).card : ℝ)) ≤ 116 * U.card := by
  have aux (b : Bool) : 2 * (𝔼 c, ((X.ordinaryPay h hi U b c).card : ℝ)) ≤
      ((∑ i ∈ U, (X.ordinary h hi i).price b : ℕ) : ℝ) :=
    (Paid.many U _ _ (fun i _ => (X.ordinary h hi i).pays G b)).real
  have hhead (D : Single V C.B.card) : D.price true ≤ 2 := by
    refine le_trans (Nat.add_le_add_left (show (∑ q ∈ D.choose.right, D.rightPrice true q) ≤
      D.choose.right.card from ?_) _) D.choose.size
    have hh (q) : D.rightPrice true q ≤ 1 := by
      unfold Single.rightPrice
      split <;> decide
    simpa using sum_le_sum (s := D.choose.right) (fun i _ => hh i)
  have head : (∑ i ∈ U, (X.ordinary h hi i).price true) ≤ U.card * 2 := by
    simpa using sum_le_sum (s := U) (fun i _ => hhead (X.ordinary h hi i))
  have both : (∑ i ∈ U, (X.ordinary h hi i).price true) +
      (∑ i ∈ U, (X.ordinary h hi i).price false) ≤ U.card * 4 := by
    rw [← sum_add_distrib]
    simpa using sum_le_sum (s := U) (fun i _ => (X.ordinary h hi i).total)
  have h₁ := (Nat.cast_le (α := ℝ)).mpr head
  have h₂ := (Nat.cast_le (α := ℝ)).mpr both
  push_cast at h₁ h₂
  have hh := aux true
  have ht := aux false
  push_cast at hh ht
  linarith

end
end Tuza.ColorPlan.RegularIndex
