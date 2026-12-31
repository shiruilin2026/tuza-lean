import Tuza.OrdinaryDraw
import Tuza.WeakEntries

/-! # Buying a single edge for two designated contacts (§14) -/
namespace Tuza.Requests
open Finset Sym2 Tickets ColorPlan
open Credits (bit Permission jointFloor)
open scoped BigOperators Classical
noncomputable section
variable {I V : Type*} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {e f g l r m p q : Sym2 V} {a x : V} {i j : I}

def requireBoth (A B : Gate I) : Gate I := fun b s => ¬A b s ∧ ¬B b s
def denied (A : Gate I) : Gate I := fun b s => ¬A b s

theorem units_nonneg (A : Gate I) : 0 ≤ units A :=
  mul_nonneg (by norm_num) (expect_nonneg fun _ _ => expect_nonneg fun _ _ => by
    unfold bit; split <;> norm_num)

theorem units_denied (A : Gate I) : units (denied A) = 116 - units A := by
  simp only [units,denied,bit_inverse,expect_sub_distrib,Fintype.expect_const]
  ring

theorem units_both (A B : Gate I) :
    units (requireBoth A B) =
    116 - units A - units B + units (fun b s => A b s ∧ B b s) := by
  have D (P Q : Prop) : bit (¬P ∧ ¬Q) = 1 - bit P - bit Q + bit (P ∧ Q) := by
    by_cases hp : P <;> by_cases hq : Q <;> norm_num [hp,hq]
  simp only [units,requireBoth,D,expect_sub_distrib,expect_add_distrib,Fintype.expect_const]
  ring

def cancelPair (A B : Gate I) (X Y : Event V) (r : Sym2 V) : Purchase I V :=
  buy (fun b s c => (¬A b s ∧ X c) ∨ (¬B b s ∧ Y c)) r

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem keep_pair (A B : Gate I) (X Y : Event V) (r : Sym2 V) (b : Bool) (s : Draw I)
    (c : V → Bool) (h : r ∉ cancelPair A B X Y r b s c) :
    (X c → A b s) ∧ (Y c → B b s) := by
  constructor
  · exact fun hx => by_contra fun ha => h (mem_buy (.inl ⟨ha,hx⟩))
  exact fun hy => by_contra fun hb => h (mem_buy (.inr ⟨hb,hy⟩))

theorem bill_cancel (A B : Gate I) (X Y : Event V) (r : Sym2 V) :
    bill (cancelPair A B X Y r) =
    units (denied A) * mass X + units (denied B) * mass Y -
      units (requireBoth A B) * mass (fun c => X c ∧ Y c) := by
  rw [cancelPair,bill_buy,← gate_bill,← gate_bill,← gate_bill]
  unfold charge
  rw [← price_add,← price_sub]
  congr 1
  funext b s c
  by_cases ha : A b s <;> by_cases hb : B b s <;> by_cases hx : X c <;> by_cases hy : Y c <;>
    norm_num [denied,requireBoth,ha,hb,hx,hy]

structure Matched (X Y : Event V) : Prop where
  first : mass X = 1/4
  second : mass Y = 1/4
  joint : 1/8 ≤ mass (fun c => X c ∧ Y c)

theorem Matched.price {X Y : Event V} (H : Matched X Y) (A B : Gate I) (r : Sym2 V) :
    bill (cancelPair A B X Y r) ≤
      87/2 - (units A + units B + units (fun b s => A b s ∧ B b s))/8 := by
  rw [bill_cancel,H.first,H.second,units_denied,units_denied]
  have h := mul_le_mul_of_nonneg_left H.joint (units_nonneg (requireBoth A B))
  linarith only [h,units_both A B]

theorem Matched.ordinary {X Y : Event V} (H : Matched X Y)
    (P Q : Permission) (u v : Bool) (hne : i ≠ j) (r : Sym2 V) :
    58 + bill (cancelPair (issued P u i) (issued Q v j) X Y r) + P.fee + Q.fee ≤ 86 := by
  have h := H.price (issued P u i) (issued Q v j) r
  rw [units_issue,units_issue,units_joint P Q u v hne] at h
  linarith only [h,Credits.class_P P Q (le_refl _)]

theorem matched_red (ht : {e,f,r} ∈ triangles G) (hu : {g,l,r} ∈ triangles G)
    (hn : ({e,f,r} : Finset _) ≠ {g,l,r}) : Matched (act e f) (act g l) :=
  ⟨activation ht,activation hu,(together ht hu hn).ge⟩

theorem matched_list (A : C.TwoEntries e f p r q) (h : IsFeasible (triangles G) F) :
    Matched (act e f) (act e p) := by
  refine ⟨activation A.first,activation A.second,?_⟩
  have heq : mass (fun c => act e f c ∨ act e p c) =
      mass (act e f) + mass (act e p) - mass (fun c => act e f c ∧ act e p c) := by
    unfold mass
    rw [← expect_add_distrib,← expect_sub_distrib]
    apply expect_congr rfl
    intro c _
    by_cases hx : act e f c <;> by_cases hy : act e p c <;> norm_num [hx,hy]
  linarith only [heq,A.mass_bound h,activation A.first,activation A.second]

end
end Tuza.Requests
