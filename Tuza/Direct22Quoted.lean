import Tuza.Direct22Many

/-! ## §21. Realizing the stated offers on the common draw -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


variable (gates : Head16 V) (debit : Edges V → ℚ) (I : Finset (Edges V)) {q : ℚ}

theorem quoted (h : IsOptimal (triangles G) F)
    (hp : K.DraftPlan S (fun b T => b = true ∧ T ∈ I) q)
    (hb : ∀ T ∈ I, ∃ e ∈ S, T ∈ C.basicTriangles e) (hi : I.card ≤ 5)
    (hh : (∑ T ∈ I, price gates debit T) ≤ q) :
    Nonempty (Pay.{v,j} K S (opening I gates) (86 - ((∑ T ∈ I, debit T : ℚ) : ℝ))) := by
  obtain ⟨B,Y,hr,hl,hY,hc⟩ := hp
  obtain ⟨W,z,hz,hw,ht,hm⟩ := many gates debit I h B.single hb
  apply Pay.plain hr Y hl W z
    (fun w s => (hz w s).relax le_rfl (by exact_mod_cast hi)) hw
  · have hu : ((markBill (C := C) Y + B.fee : ℚ) : ℝ) +
        ((∑ T ∈ I, price gates debit T : ℚ) : ℝ) ≤ 86 := by
      rw [← Rat.cast_add]
      exact_mod_cast (show markBill (C := C) Y + B.fee +
        (∑ T ∈ I, price gates debit T) ≤ 86 by linarith only [hY,hh])
    linarith only [ht,hu]
  intro w s b σ c T e k H hd hn hy hg
  refine (hc b σ c T e k H hd hn hy).imp_right ?_
  rintro ⟨rfl,hr⟩
  exact ⟨rfl,hr,hm w s K σ c T hr hn hg⟩

theorem realize (h : IsOptimal (triangles G) F) (L : DraftRow K S)
    (hh : ∀ T ∈ L.requests, price gates debit T ≤ L.offer.price) :
    Nonempty (Pay.{v,j} K S (opening L.requests gates)
      (86 - ((∑ T ∈ L.requests, debit T : ℚ) : ℝ))) := by
  refine quoted gates debit L.requests h
    ⟨L.ticket,L.pay,L.roles,L.local_heads,L.amount,L.protects⟩ ?_ (L.short.trans (by decide)) ?_
  · intro T ht
    obtain ⟨e,he,hT,_⟩ := (L.duties T ht).duty.basic
    exact ⟨e,he,hT⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh

end
end Tuza.ColorPlan.RegularIndex.Direct22
