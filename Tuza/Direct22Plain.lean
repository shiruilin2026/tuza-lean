import Tuza.Direct22Pay
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


variable {O O' : Omission V} {q q' : ℝ} {B : C.TicketSite S}

theorem empty_bound (C : ColorPlan G F) :
    C.MarkBound (fun _ _ _ => ∅) (fun _ _ _ => 0) 21 6 :=
  ⟨by simp,fun _ => (Cut.IntegerBill.zero _ _).relax le_rfl (by norm_num)⟩

theorem Pay.owned (hr : B.DuoRoles) (Y : JointDraw V → Coin V → C.MarkBuy)
    (y : JointDraw V → Coin V → C.MarkTally)
    (hl : ∀ w s, C.MarkBound (Y w s) (y w s) 21 6)
    (hw : ∀ w s σ c e, e ∈ Y w s true σ c → fixed C S e)
    (hp : (𝔼 w, 𝔼 s, C.tallyWeight (y w s)) + (B.fee : ℝ) ≤ q)
    (hc : ∀ w s b σ c T e k, C.Incidence S T e k → (¬C.Dispensable S T ∨ k ∉ extended G F) →
      ¬K.secured b σ c T → Disjoint T (Y w s b σ c) → B.Due T b c ∨ O w s b T) :
    Nonempty (Pay.{v,j} K S O q) := by
  refine ⟨⟨B,?_,Y,fun _ _ _ _ _ => ∅,y,fun _ _ _ _ _ => 0,hl,
    fun _ _ => empty_bound C,?_,fun _ _ _ _ j hj => ((hr.safe j).1 hj).elim,
    by simp,?_⟩⟩
  · intro j
    rcases (hr j).1 with he|he <;> simp [he]
  · simpa only [show C.tallyWeight (fun _ _ _ => 0) = 0 by simp [tallyWeight],add_zero] using hp
  intro J _ A D _ H w s b σ c U hu T e k I hd hn _
  by_cases hh : Disjoint T (Y w s b σ c)
  · exact (hc w s b σ c T e k I hd hn hh).imp_left H.duty
  obtain ⟨e,he,hy⟩ := not_disjoint_iff.mp hh
  exact .inl (H.fixed_hit hr he (hu hy) (by rintro rfl; exact hw w s σ c e hy))

theorem Pay.plain (hr : B.DuoRoles) (Y : C.MarkBuy)
    (hl : ∀ σ, Cut.Reads 21 (Y true σ))
    (W : JointDraw V → Coin V → C.MarkBuy) (z : JointDraw V → Coin V → C.MarkTally)
    (hz : ∀ w s, C.MarkBound (W w s) (z w s) 21 5)
    (hw : ∀ w s σ c e, e ∈ W w s true σ c → fixed C S e)
    (hp : (𝔼 w, 𝔼 s, C.tallyWeight (z w s)) + ((markBill (C := C) Y + B.fee : ℚ) : ℝ) ≤ q)
    (hc : ∀ w s b σ c T e k, C.Incidence S T e k → (¬C.Dispensable S T ∨ k ∉ extended G F) →
      ¬K.secured b σ c T → Disjoint T (Y b σ c) → Disjoint T (W w s b σ c) →
        B.Due T b c ∨ O w s b T) :
    Nonempty (Pay.{v,j} K S O q) := by
  let G₁ : C.MarkBuy := fun b σ c => (Y b σ c).filter (fixed C S)
  let G₂ : C.MarkBuy := fun b σ c => (Y b σ c).filter (fun e => ¬fixed C S e)
  let P w s : C.MarkBuy := fun b σ c => G₁ b σ c ∪ W w s b σ c
  have h₁ : C.MarkBound G₁ (total16 C G₁) 21 1 := MarkBound.exact_size fun σ =>
    (hl σ).map (fun E => (E.filter (fixed C S)).card)
  have h₂ : C.MarkBound G₂ (total16 C G₂) 21 1 := MarkBound.exact_size fun σ =>
    (hl σ).map (fun E => (E.filter (fun e => ¬fixed C S e)).card)
  refine ⟨⟨B,?_,P,fun _ _ => G₂,fun w s b σ c => total16 C G₁ b σ c + z w s b σ c,
    fun _ _ => total16 C G₂,fun w s => (h₁.union (hz w s)).relax le_rfl (by norm_num),
    fun _ _ => h₂.relax le_rfl (by norm_num),?_,fun _ _ _ _ j hj => ((hr.safe j).1 hj).elim,?_,?_⟩⟩
  · intro j
    rcases (hr j).1 with he|he <;> simp [he]
  · have he : C.tallyWeight (total16 C G₁) + C.tallyWeight (total16 C G₂) =
        (markBill (C := C) Y : ℝ) := by
      rw [←C.tally_add,←C.tally_exact]
      congr 1
      funext b σ c
      unfold total16 G₁ G₂
      exact_mod_cast card_filter_add_card_filter_not (s := Y b σ c) (fixed C S)
    simp only [C.tally_add,expect_add_distrib,Fintype.expect_const]
    rw [Rat.cast_add] at hp
    linarith only [he,hp]
  · intro j _ Z hZ p r H w s σ c
    apply disjoint_left.mpr
    intro e he hy
    apply (mem_filter.mp hy).2
    rw [mem_insert,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact .inr (.inr ⟨Z,hZ,H.first⟩)
    · exact .inl H.second
    exact .inr (.inl H.outer)
  intro J _ A D _ L w s b σ c U hu T e k I hd hn hg
  by_cases hh : Disjoint T (P w s b σ c)
  · have hY : Disjoint T (Y b σ c) := by
      apply disjoint_left.mpr
      intro e he hy
      by_cases hv : fixed C S e
      · exact disjoint_left.mp hh he (mem_union_left _ (mem_filter.mpr ⟨hy,hv⟩))
      exact disjoint_left.mp hg he (mem_filter.mpr ⟨hy,hv⟩)
    exact (hc w s b σ c T e k I hd hn hY (hh.mono_right subset_union_right)).imp_left L.duty
  obtain ⟨e,he,hy⟩ := not_disjoint_iff.mp hh
  apply Or.inl
  refine L.fixed_hit hr he (hu hy) ?_
  rintro rfl
  exact (mem_union.mp hy).elim (fun hy => (mem_filter.mp hy).2) (hw w s σ c e)

end
end Tuza.ColorPlan.RegularIndex.Direct22
