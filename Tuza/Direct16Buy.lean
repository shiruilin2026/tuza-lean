import Tuza.Direct16Core
import Tuza.Draft21Three
import Tuza.LocalLong

/-! ## §16. Buy an edge on one activation, or on either of two activations

A permission is fixed before coloring the vertices. Thus the two permissions
for the long demand may be dependent. We only use their actual joint mass. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    (A : X.MultipleRow i) (K : C.BlockKit) (P : X.Plans)

namespace MultipleRow


open Credits (bit)

def trigger16 (e : Sym2 V) (H : Event V) (c : V → Bool) : Edges V :=
  if H c then {e} else ∅

def billed16 (Y : (V → Bool) → Edges V) : ℚ :=
  72 * (𝔼 c, ((Y c).card : ℚ))

theorem triggered16 (e : Sym2 V) (H : Event V) :
    billed16 (trigger16 e H) = 72 * mass H := by
  unfold billed16 mass
  congr 1
  apply expect_congr rfl
  intro c _
  by_cases ha : H c <;> simp [trigger16,ha]

theorem buyOne16 (e : Sym2 V) {H : Event V} (hp : mass H = 1/4) (p : Prop) :
    billed16 (trigger16 e (fun c => p ∧ H c)) = 18 * bit p := by
  rw [triggered16]
  by_cases h : p
  · simp only [h,true_and,hp,bit]; norm_num
  simp [h,mass]

theorem buyPair16 (e : Sym2 V) {H J : Event V} (hp : Matched H J) (p q : Prop) :
    billed16 (trigger16 e (fun c => p ∧ H c ∨ q ∧ J c)) ≤
      18 * bit p + 18 * bit q - 9 * bit (p ∧ q) := by
  by_cases h : p
  · by_cases hh : q
    · rw [triggered16]
      have hsum : mass (fun c => H c ∨ J c) =
          mass H + mass J - mass (fun c => H c ∧ J c) := by
        unfold mass
        rw [← expect_add_distrib,← expect_sub_distrib]
        apply expect_congr rfl
        intro c _
        by_cases h₁ : H c <;> by_cases h₂ : J c <;> norm_num [h₁,h₂]
      simp only [h,hh,true_and,Credits.bit_yes trivial,hsum,hp.first,hp.second]
      linarith only [hp.joint]
    simpa [hh,h] using (buyOne16 e hp.first p).le
  simpa [h] using (buyOne16 e hp.second q).le

def heads16 (C : ColorPlan G F) (Y : (V → Bool) → Edges V) : C.MarkBuy :=
  fun b _ c => if b then Y c else ∅

def total16 (C : ColorPlan G F) (Z : C.MarkBuy) : C.MarkTally :=
  fun b σ c => (Z b σ c).card

theorem headBill16 (C : ColorPlan G F) (Y : (V → Bool) → Edges V) :
    C.tallyWeight (total16 C (heads16 C Y)) = (billed16 Y : ℝ) := by
  unfold total16
  rw [C.tally_exact]
  simp [markBill,heads16,billed16]

theorem price16 (C : ColorPlan G F) (Y : JointDraw V → Coin V → (V → Bool) → Edges V)
    (q : JointDraw V → Coin V → ℚ) (hp : ∀ w s, billed16 (Y w s) ≤ q w s) :
    (𝔼 w, 𝔼 s, C.tallyWeight (total16 C (heads16 C (Y w s)))) ≤
      ((𝔼 w, 𝔼 s, q w s : ℚ) : ℝ) := by
  simp only [headBill16]
  have hh := Rat.cast_le (K := ℝ) |>.mpr
    (expect_le_expect (s := univ) (fun w _ => expect_le_expect (s := univ) (fun s _ => hp w s)))
  simpa only [Fintype.expect_eq_sum_div_card,Rat.cast_div,Rat.cast_sum,
    Rat.cast_natCast] using hh

variable (gates : Head16 V) (debit : Edges V → ℚ)

def tariff16 (X : C.RegularIndex) (i : Fin (singleCount F)) (T : Edges V) :=
  X.designationFee i T false + debit T

include h in
theorem point16 (hl : T ∈ A.localContacts)
    (hp : individual16 gates debit X i T ≤ A.limit16 T) :
    ∃ Y : JointDraw V → Coin V → C.MarkBuy,
      (∀ w s σ, Cut.Reads 4 (Y w s true σ)) ∧
      (𝔼 w, 𝔼 s, C.tallyWeight (total16 C (Y w s))) + (tariff16 debit X i T : ℝ)
        ≤ (A.limit16 T : ℝ) ∧
      (∀ w s σ c, ∀ f ∈ Y w s true σ c, f ∈ X.entry i) ∧
      ∀ w s σ c, ¬K.secured true σ c T → Disjoint T (Y w s true σ c) → ¬ gates T w s := by
  obtain ⟨e,he,hb⟩ := A.basic_at h hl
  obtain ⟨H,f,hf,r,_,rfl⟩ := C.mem_basicTriangles.mp hb
  let T : Edges V := {e,f,r}
  let Y w s := trigger16 e (fun c => gates T w s ∧ act e f c)
  refine ⟨fun w s => heads16 C (Y w s),?_,?_,?_,?_⟩
  · intro w s σ
    exact (act_local e f).by_one (Y w s) (fun _ _ h => by simp [Y,trigger16,h])
  · have hw := price16 C Y (fun w s => 18 * bit (gates T w s))
      (fun w s => (buyOne16 e (Tuza.Requests.activation H) _).le)
    simp only [← mul_expect] at hw
    have hh : ((tariff16 debit X i T + 18 * chance16 (gates T) : ℚ) : ℝ) ≤
        (A.limit16 T : ℝ) := Rat.cast_le.mpr hp
    simp only [Rat.cast_add,chance16] at hh
    exact (add_le_add hw le_rfl).trans (by rw [add_comm]; exact hh)
  · intro w s σ c a ha
    change a ∈ Y w s c at ha
    unfold Y trigger16 at ha
    split at ha
    · exact (mem_singleton.mp ha).symm ▸ he
    exact False.elim (notMem_empty _ ha)
  intro w s σ c hn hd hg
  have ha := BlockKit.unpaid_act hn (C.single_edge_blue h.feasible (X.entry_single i) he)
    (C.nonbase_blue hf)
  change gates T w s at hg
  exact disjoint_left.mp hd (by simp : e ∈ ({e,f,r} : Edges V))
    (show e ∈ Y w s c by simp [Y,trigger16,hg,ha])


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
