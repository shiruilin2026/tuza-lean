import Tuza.LocalMarkClaim
import Tuza.BaseMix
import Tuza.DispPrice

/-! # Localizing the pair payment without a length bound on the long demand -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

variable {d p q l m a : Sym2 V}


theorem pair_long_local (he : e ∈ G.edgeSet) (A : C.PayTogether T U r)
    (hh : ∀ ⦃W g k⦄, C.Incidence (X.entry i) W g k → g = e ∨ W = T ∨ W = U) :
    X.LocalContributes P D i (203/2) 8 1 := by
  obtain ⟨M,N,H⟩ := A
  let B := Tuza.Requests.long (ContactIndex V) e
  let F' := noneAllowed (ContactIndex V)
  let R := cancelPair F' F' M N r
  have hr : Cut.Reads 6 (trace G {T,U}) :=
    (trace_local G {T,U}).mono (Nat.mul_le_mul_right 3 card_le_two)
  choose Y hy hY using fun s => hr.cheapest (R true s)
  let Z : SplitPurchase V := fun b => if b then Y else R false
  have hz : Tuza.Requests.bill Z ≤ Tuza.Requests.bill R := by
    apply price_mono
    rintro (_|_) s c
    · exact le_rfl
    exact Nat.cast_le.mpr (hY s c).1
  refine LocalContributes.of_size (Q := X.noRequests) (B := fun b s c => B b s c ∪ Z b s c)
    ?_ ?_ ?_
  · rw [X.no_orders,zero_add]
    have hl : Tuza.Requests.bill B = 58 := long_edge_bill _ he
    have hu : Tuza.Requests.bill R ≤ 87/2 := H.rates.full _ r
    have hp := (Rat.cast_le (K := ℝ)).mpr (show Tuza.Requests.bill
      (fun b s c => B b s c ∪ Z b s c) ≤ 203/2 by linarith only [bill_union B Z,hl,hu,hz])
    exact hp.trans (by norm_num)
  · intro K b σ c s W g k J _ hn hd
    obtain ⟨hl,hu⟩ := disjoint_union_right.mp hd
    exfalso
    rcases hh J with hge|hw
    · subst g
      exact disjoint_left.mp hl J.demand_mem (mem_buy (J.unpaid hn).1)
    have hp : ∀ d, ¬K.secured b σ d W → ¬Disjoint W (R b s d) := by
      intro d
      have hm := H.protects F' F' K b σ d s
      rcases hw with rfl|rfl
      · exact hm.1
      exact hm.2
    cases b
    · exact hp c hn hu
    obtain ⟨d,he,hb⟩ := (hY s c).2
    have hs := trace_secured J.1 (show W ∈ ({T,U} : Finset _) by simp only [mem_insert,mem_singleton]; exact hw) he K σ
    exact hp d (fun ht => hn (hs.mp ht)) (hb ▸ (show Disjoint W (Y s c) from hu))
  intro s
  have hb : Cut.Reads 2 (B true s) :=
    (Cut.Reads.same e).by_one _ fun c d h => by simp [B,Tuza.Requests.long,buy,crossing,h]
  exact (hb.binary (hy s)).map Finset.card

theorem pair_mark_local (he : e ∈ G.edgeSet) (A : C.PayTogether T U r)
    (hh : ∀ ⦃W g k⦄, C.Incidence (X.entry i) W g k → g = e ∨ W = T ∨ W = U) :
    X.LocalMarkClaim P K D L i (203/2) :=
  X.local_claim_page P K D L
    ((X.page_constant_local P D L (X.pair_long_local P D he A hh)).relax le_rfl
      (by decide) (by norm_num))

end
end Tuza.ColorPlan.RegularIndex

