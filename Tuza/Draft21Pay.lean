import Tuza.Draft21Three
import Tuza.Draft21Split

/-! Section 21. The payment on a quoted contact is an actual purchase
on the chosen fraction of heads and uses just the cut bits of its two
blue edges. The quote is charged only once. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


structure Permissions where
  gate : B → Edges V → Gate (ContactIndex V)
  budget : ∀ i, ∀ T ∈ (A.row i).requests, units (gate i T) * (1/4) ≤ (A.row i).offer.price
  coordinate : ∀ i, ∀ T ∈ (A.row i).requests, Opposite (X := X) i T →
    gate i T = A.gate i T
  heads : ∀ i T s, ¬gate i T false s

def ordinary (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) : A.Permissions :=
  ⟨A.gate,fun _ _ ht => A.gate_cost h hi ht,fun _ _ _ _ => rfl,fun _ _ _ hh => by cases hh.1⟩

namespace Permissions
variable {A} (P : A.Permissions) {s : Draw (ContactIndex V)} {σ : C.B → Fin 3} {c : V → Bool}

include h hi in
theorem complementary (ht : T ∈ (A.row i).requests) (hne : j ≠ i)
    (hu : T ∈ (A.row j).requests) :
    P.gate i T true s ↔ ¬ P.gate j T true s := by
  rw [P.coordinate i T ht ⟨j,hne,((A.row j).duties _ hu).meets⟩,
    P.coordinate j T hu ⟨i,hne.symm,((A.row i).duties _ ht).meets⟩]
  exact A.split h hi ht hne hu s

include h in
theorem exact_payment (i : B) (u : (A.row i).requests) :
    ∃ Y : SplitPurchase V, (∀ s, Cut.Reads 4 (Y true s)) ∧
      Tuza.Requests.bill Y = units (P.gate i u) * (1/4) ∧
      ∀ s σ c, P.gate i u true s → ¬K.secured true σ c u → ¬Disjoint u.val (Y true s c) := by
  obtain ⟨e,he,p,r,F,hT,_⟩ := ((A.row i).duties u u.property).side
  let Y : SplitPurchase V := Tuza.Requests.buy (fun b s c => P.gate i u b s ∧ act e p c) e
  refine ⟨Y,fun s => buy_local ((act_local e p).map (fun v => P.gate i u true s ∧ v)) e,?_,?_⟩
  · unfold Y
    rw [bill_buy,gate_bill,Tuza.Requests.activation F.triangle]
  intro s σ c hs hn
  rw [hT] at hn ⊢
  have ha := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible (X.entry_single i) he)
    (C.nonbase_blue F.partner)
  exact not_disjoint_iff.mpr ⟨e,by simp,mem_buy ⟨hs,ha⟩⟩

include h in
theorem one (i : B) (u : (A.row i).requests) :
    ∃ Y : SplitPurchase V, (∀ s, Cut.Reads 4 (Y true s)) ∧
      Tuza.Requests.bill Y ≤ (A.row i).offer.price ∧
      ∀ s σ c, P.gate i u true s → ¬K.secured true σ c u → ¬Disjoint u.val (Y true s c) := by
  obtain ⟨Y,hY,hp,hc⟩ := P.exact_payment h i u
  exact ⟨Y,hY,hp.le.trans (P.budget _ _ u.property),hc⟩

def unused (i : B) : ℚ :=
  ∑ j : (A.row i).requests, ((A.row i).offer.price - units (P.gate i j) * (1/4))

theorem unused_nonneg (i : B) : 0 ≤ P.unused i :=
  sum_nonneg fun j _ => sub_nonneg.mpr (P.budget _ _ j.property)

/-- A single row, together with the pointwise local integer tally and
the permission cost averaged over the auxiliary draw. -/
structure Receipt (i : B) where
  bought : Draw (ContactIndex V) → C.MarkBuy
  tally : Draw (ContactIndex V) → C.MarkTally
  bound : ∀ s, C.MarkBound (bought s) (tally s) 21 3
  net : (𝔼 s, C.tallyWeight (tally s)) + (↑(A.row i).ticket.fee : ℝ) + P.unused i ≤ 86
  retained : ∀ s b σ c, (A.row i).pay b σ c ⊆ bought s b σ c
  pays : ∀ T ∈ (A.row i).requests, ∀ s σ c, P.gate i T true s →
    ¬K.secured true σ c T → ¬Disjoint T (bought s true σ c)

theorem Receipt.cost {P : A.Permissions} (R : P.Receipt i) :
    (𝔼 s, C.tallyWeight (R.tally s)) + (↑(A.row i).ticket.fee : ℝ) ≤ 86 :=
  (le_add_of_nonneg_right (Rat.cast_nonneg.mpr (P.unused_nonneg i))).trans R.net

include h in
theorem receipt (i : B) : Nonempty (P.Receipt i) := by
  choose Y hy hp hc using P.exact_payment h i
  let D (s : Draw (ContactIndex V)) (u : (A.row i).requests) : C.MarkBuy :=
    fun b _ => Y u b s
  let t (s : Draw (ContactIndex V)) (u : (A.row i).requests) : C.MarkTally :=
    fun b σ c => ((D s u b σ c).card : ℝ)
  let R := A.row i
  let be (s : Draw (ContactIndex V)) (b : Bool) σ c :=
    R.pay b σ c ∪ MarkBuy.pack (C := C) (D s) b σ c
  let u (s : Draw (ContactIndex V)) : C.MarkTally :=
    fun b σ c => ((R.pay b σ c).card : ℝ) + ∑ j, t s j b σ c
  refine ⟨⟨be,u,?_,?_,fun _ _ _ _ => subset_union_left,?_⟩⟩
  · intro s
    have hm := MarkBound.exact_size (C := C) (A := R.pay)
      (fun σ => (R.local_heads σ).map Finset.card)
    have hn : Fintype.card ↥(A.row i).requests ≤ 3 := by
      rw [Fintype.card_coe]
      exact (A.row i).short
    have hx := three_bills (A := D s) hn (fun j _ => hy j s)
    exact (hm.union hx).relax (by decide) (by norm_num)
  · have ht (s) : C.tallyWeight (u s) =
        (markBill (C := C) R.pay : ℝ) + ∑ j, C.tallyWeight (t s j) := by
      unfold u
      rw [C.tally_add,C.tally_exact,C.tally_sum]
    have he (j) : (𝔼 s, C.tallyWeight (t s j)) = (Tuza.Requests.bill (Y j) : ℝ) := by
      simp only [t,C.tally_exact,← mark_splits (C := C) (Y j)]
      simp [D,Fintype.expect_eq_sum_div_card]
    simp only [ht,expect_add_distrib,Fintype.expect_const,expect_sum_comm,he]
    rw [unused,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    have ha := (Rat.cast_le (K := ℝ)).mpr R.amount
    simp only [hp]
    push_cast at ha ⊢
    unfold R at *
    linarith only [ha]
  intro T ht s σ c hg hu hd
  exact hc ⟨T,ht⟩ s σ c hg hu (hd.mono_right
    ((subset_biUnion_of_mem (fun j => D s j true σ c) (mem_univ ⟨T,ht⟩)).trans subset_union_right))

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex

