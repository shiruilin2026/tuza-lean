import Tuza.Direct15Pair
import Tuza.Direct15Double
import Tuza.Direct22Plain

/-! # Sections 15 and 17 on the common draw
The same priority order and contact coordinate are used for each row.
Regular orders and prepaid K contacts are deducted before pooling. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Draft14 Direct22
open MultipleRow (total16)
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {P : X.Plans} {K : C.BlockKit} {D : Finset (Edges V)} {L : C.KLabels D}
    {M : ShortGrouping D L.red L.spoke} {T : Edges V}
    {o i : Fin (singleCount F)} {inbox : Finset (Edges V)} {allow : Allow V}
    {f g r e k : Sym2 V} {E B : Finset (Fin (singleCount F))}
    {b : Bool} {s : Coin V} {w : JointDraw V}

def omitU (R : ReceiptU.{v,j} L M X P o f inbox) : Omission V :=
  fun w _ b T => b = true ∧ inbox = ∅ ∧ (∃ k, C.Incidence (X.entry o) T f k) ∧
    outU L M X o f R.orders w.1 T

def omit2 (R : Receipt2 L M X P o f r inbox allow) : Omission V :=
  fun w s b T => b = true ∧ (∃ k, C.Incidence (X.entry o) T f k) ∧
    out2 L M X inbox allow o f r R.orders (w.1,s) T

def Pair.omitP (R : Pair.Receipt X P E B o f g r) : Omission V :=
  fun _ s b T => Pair.released X E B o f g r R.orders s b T

theorem ReceiptU.pay (R : ReceiptU.{v,j} L M X P o f inbox) (K : C.BlockKit) :
    Nonempty (Pay.{v,j} K (X.entry o) (omitU R)
      (86 + transfer inbox - X.totalOrders P R.orders - debitK L M X o f inbox)) := by
  refine ⟨⟨R.site,fun i => by simp [R.roles i],fun w _ => R.buy w.1,fun _ _ _ _ _ => ∅,
    fun w _ => R.tally w.1,fun _ _ _ _ _ => 0,
    fun w _ => (R.bound w.1).relax (by decide) (by norm_num),
    fun _ _ => empty_bound C,?_,fun w _ Z hZ i _ => R.rule w.1 Z hZ i,by simp,?_⟩⟩
  · simp only [show C.tallyWeight (fun _ _ _ => 0) = 0 by simp [tallyWeight],add_zero,
      Fintype.expect_const]
    rw [mean_first (fun π => C.tallyWeight (R.tally π))]
    linarith only [R.cost]
  intro J _ A D hsep hl w s b σ c U hu T e k I _ hn _
  rcases R.cover A D hsep hl.here hl.only K w.1 b σ c U hu T e k I hn with hh|⟨hb,hd,rfl,ho⟩
  · exact .inl hh
  exact .inr ⟨hb,hd,⟨k,I⟩,ho⟩

theorem mean_both (f : Draw2 V → ℝ) :
    (𝔼 w : JointDraw V, 𝔼 s : Coin V, f (w.1,s)) = 𝔼 z, f z := by
  rw [mean_first (fun π => 𝔼 s, f (π,s)),←univ_product_univ,expect_product]

theorem Receipt2.pay (R : Receipt2 L M X P o f r inbox allow) (K : C.BlockKit) :
    Nonempty (Pay.{v,j} K (X.entry o) (omit2 R)
      (85 - X.totalOrders P R.orders - (L.pay M ∅ (X.entry o) f : ℝ))) := by
  apply Pay.owned R.roles (fun w s => R.buy (w.1,s)) (fun w s => R.tally (w.1,s))
    (fun w s => (R.bound (w.1,s)).relax (by decide) (by norm_num))
  · intro w s σ c e he
    exact (R.own (w.1,s) σ c e he).imp_right Or.inl
  · rw [mean_both (fun z => C.tallyWeight (R.tally z))]
    linarith only [R.cost]
  intro w s b σ c T e k I _ hn hd
  rcases R.cover K (w.1,s) b σ c T e k I hn hd with hh|⟨hb,rfl,ho⟩
  · exact .inl hh
  exact .inr ⟨hb,⟨k,I⟩,ho⟩

theorem Pair.Receipt.pay (R : Pair.Receipt X P E B o f g r) (K : C.BlockKit) :
    Nonempty (Pay.{v,j} K (X.entry o) (Pair.omitP R)
      (337/4 - X.totalOrders P R.orders)) := by
  let Y (s : Coin V) : C.MarkBuy := fun b _ c => R.buy b s c
  have hh (s : Coin V) : C.MarkBound (Y s) (total16 C (Y s)) 12 1 :=
    MarkBound.exact_size fun _ => (R.bound s).map (fun U => U.card)
  apply Pay.owned R.roles (fun _ s => Y s) (fun _ s => total16 C (Y s))
    (fun _ s => (hh s).relax (by decide) (by norm_num))
  · intro w s σ c e he
    exact (R.own s c e he).imp_right Or.inl
  · simp only [tallyWeight,total16,Y,Fintype.expect_const,←split_expectation]
    linarith only [R.cost]
  intro w s b σ c T e k I _ hn hd
  exact R.cover K b σ c s T e k I hn hd

end
end Tuza.ColorPlan.RegularIndex.Direct15

