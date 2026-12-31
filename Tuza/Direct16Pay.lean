import Tuza.Direct16Wire
import Tuza.Direct22Plain

/-! ## §16. Handing the settled row to the common ticket sheet -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets FullCut
open Tuza.Requests (act act_local crossing)
open scoped BigOperators Classical
noncomputable section
universe v₀ j₀
variable {V : Type v₀} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {e f g k r p q d t : Sym2 V} {u v x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

namespace RegularIndex
open Tuza.Requests
open Draft14 (Coin)
variable {X : C.RegularIndex} {i : Fin (singleCount F)}
    {A : X.MultipleRow i} {K : C.BlockKit} {P : X.Plans}

namespace MultipleRow


open Draft14 Draft14.Direct20 Direct22
variable {gates : Head16 V} {debit : Edges V → ℚ} {I : Finset (Edges V)}
    {w : JointDraw V} {s : Coin V} {b : Bool}

namespace Receipt16

variable (R₀ : A.Receipt16 K P gates debit I)

def omit16 : Omission V := fun w s b T =>
  b = true ∧ T ∉ I ∧
    ((X.ToRegular i T ∧ X.fulfills i T R₀.orders b) ∨
     (¬ X.ToRegular i T ∧ (T ∈ A.receive16 ∨ T ∈ A.ask16 ∧ ¬ gates T w s)))

def net16 : ℝ := 86 + 39/4 * I.card - X.totalOrders P R₀.orders -
    ((∑ T ∈ A.ask16, debit T : ℚ) : ℝ)

theorem pay : Nonempty (Pay.{v₀,j₀} K (X.entry i) R₀.omit16 R₀.net16) := by
  apply Pay.owned R₀.roles R₀.buy R₀.tally
    (fun w s => (R₀.bound w s).relax le_rfl (by norm_num))
  · intro w s σ c e he
    exact (R₀.own w s σ c e he).imp_right Or.inl
  · unfold net16
    linarith only [R₀.cost]
  intro w s b σ c T e k H _ hn hd
  exact R₀.cover w s b σ c T e k H hn hd

theorem open16 (hn : ¬X.ToRegular i T) (hm : R₀.omit16 w s b T) :
    b = true ∧ T ∉ I ∧ (T ∈ A.receive16 ∨ T ∈ A.ask16 ∧ ¬ gates T w s) :=
  ⟨hm.1,hm.2.1,(hm.2.2.resolve_left fun hh => hn hh.1).2⟩

theorem regular16 (hn : X.ToRegular i T) (hm : R₀.omit16 w s b T) :
    X.fulfills i T R₀.orders b :=
  (hm.2.2.resolve_right fun hh => hh.1 hn).2

variable (W₀ : Wire X)
include h hi

theorem c4 (hl : i ∈ late X) (hw : A.wire16 ⊆ W₀.U)
    (a : C.scarceSites) (hr : (W₀.policy h).Y.rate a = .C4)
    (J : C.PriorityJoin a.val (X.entry i) g f r)
    (hm : R₀.omit16 w s true {g,f,r}) : r ∈ (W₀.policy h).Q a := by
  obtain ⟨j,hj⟩ := (X.mem _).mp J.left
  have ht : j ∈ team X := (in_team X).mpr (mem_union_right _
    (mem_union_left _ (hj.symm ▸ a.property)))
  let z : Call X {g,f,r} :=
    ⟨i,j,f,g,r,hl,ht,by rw [hj]; exact J.flip,insert_comm _ _ _⟩
  have hh := (R₀.open16 (wire_no_reg16 h z rfl) hm).2.2
  exact A.wire_c4 h hi W₀ hl hw J hr (hh.symm.imp_left And.left)

theorem excludes20 (hw : A.wire16 ⊆ W₀.U) (hl : i ∈ late X)
    (hh : ∀ T ∈ A.ask16, Nonempty (Call X T) → ∀ w s, A.wireGate16 P W₀ h T w s → gates T w s)
    (hm : R₀.omit16 w s b T) : ¬(W₀.policy h).refers P w i T := by
  intro hd
  have hd' := hd
  obtain ⟨U,hU,g,f,r,J,rfl,_⟩ := hd'
  obtain ⟨j,rfl⟩ := (X.mem U).mp J.left
  let z : Call X {g,f,r} :=
    ⟨i,j,f,g,r,hl,(in_team X).mpr hU,J.flip,insert_comm _ _ _⟩
  rcases (R₀.open16 (wire_no_reg16 h z rfl) hm).2.2 with ht|⟨ht,hg⟩
  · exact A.receive_refers16 h hi P (W₀.policy h) ht hd
  exact hg (hh _ ht ⟨z⟩ w s (A.wire_owe16 P W₀ z h hw rfl hd s))

end Receipt16


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
