import Tuza.Direct16Spoke

/-! ## §16. Combining the conditional tickets with the designation prices -/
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

variable {I : Finset (Edges V)}

include h hi
theorem spoke_zero16 (hl : A.Low) (hs : ¬A.single16) (hx : A.x16 = 0) (hy : A.y16 = 0)
    (D : C.Primary A.short p r) (B : C.Primary A.long q r) (hI : I ⊆ A.receive16) :
    Nonempty (A.Core16 K P I) := by
  obtain ⟨hf,hg,hfg⟩ := A.arms h
  have he : I = ∅ := subset_empty.mp (by simpa [receive16,hl.2,hl.1,hy] using hI : I ⊆ ∅)
  subst I
  have hm := A.mate16 h D B
  have hr := A.spoke_price16 hl hs hx hm B.basic
  have H := D.payment h B (X.entry_single i) hg hf hfg
  let Z := pairedRed A.short p A.long q r
  have hz : billed16 Z ≤ 27 := by
    have hh := buyPair16 r H.rates True True
    norm_num at hh
    have heq : Z = trigger16 r (fun c => act A.short p c ∨ act A.long q c) := by
      funext c
      by_cases hu : act A.short p c ∨ act A.long q c <;> simp only [Z,pairedRed,trigger16,hu,↓reduceIte]
    exact heq.symm ▸ hh
  refine A.make16 h hi K P ∅ (TicketSite.nil C (X.entry_single i))
    (fun j => (notMem_empty _ j.property).elim) X.noRequests Z
    ((pairedRed_local _ _ _ _ _).mono (by decide)) ?_ ?_ ?_
  · intro c e he
    unfold Z pairedRed at he
    split at he
    · exact .inr ((mem_singleton.mp he).symm ▸ D.outer)
    exact (notMem_empty _ he).elim
  · have hp := (Rat.cast_le (K := ℝ)).mpr hz
    have ht := (Rat.cast_le (K := ℝ)).mpr A.tails_cap16
    rw [TicketSite.nil_fee,X.no_orders,hr,hy]
    norm_num at hp ht ⊢
    linarith only [hp,ht]
  intro σ c T e k J hn hd
  have ht := (J.at_outer h.feasible hn).1
  rcases A.side16 J with rfl|rfl
  · have hE : C.exteriorBases A.short = ∅ := card_eq_zero.mp hy
    have hT := J.basic (ht.resolve_right fun t => notMem_empty _ (hE ▸ J.option t))
    obtain rfl := D.singleton A.sizes.short hT
    have ha := (H.need K true σ c).1 hn
    exact False.elim (disjoint_left.mp hd H.left (by simp [Z,pairedRed,ha]))
  have hE : C.exteriorBases A.long = ∅ := card_eq_zero.mp hx
  have hT := J.basic (ht.resolve_right fun t => notMem_empty _ (hE ▸ J.option t))
  refine .inr ⟨notMem_empty _,.inl ?_⟩
  have hA : A.ask16 = C.basicTriangles A.long \ A.mates16 := by
    simp [ask16,hl.2,hs,hy]
  rw [hA,hm]
  refine mem_sdiff.mpr ⟨hT,?_⟩
  intro ht
  obtain rfl := mem_singleton.mp ht
  have hb := (H.need K true σ c).2 hn
  exact disjoint_left.mp hd H.right (by simp [Z,pairedRed,hb])

theorem spoke_unpaid16 (hl : A.Low) (hs : ¬A.single16) (hx : A.x16 = 0)
    (hy : A.y16 = 1 ∨ A.y16 = 2)
    (D : C.Primary A.short p r) (B : C.Primary A.long q r) (hsp : C.OrdinarySpoke p) :
    Nonempty (A.Core16 K P ∅) := by
  have hm := A.mate16 h D B
  have hr := A.spoke_price16 hl hs hx hm B.basic
  obtain ⟨R,hR,hfee,hz,ho,hc⟩ := A.spoke_ticket16 h K (by omega) D hsp
  have hQ : ∃ Q : X.Orders, X.totalOrders P Q ≤ (if A.y16 = 1 then 0 else 4) ∧
      (A.y16 = 2 → X.fulfills i {A.long,q,r} Q true) := by
    rcases hy with hy|hy
    · refine ⟨X.noRequests,by simp [X.no_orders,hy],fun hh => ?_⟩
      omega
    obtain ⟨Q,hQ,hf⟩ := X.designation_order h hi P i {A.long,q,r} false
    refine ⟨Q,hQ.trans ?_,fun _ => hf true (.inr rfl)⟩
    rw [hy]
    unfold designationFee
    split <;> norm_num
  obtain ⟨Q,hQ,hf⟩ := hQ
  refine A.make16 h hi K P ∅ R hR Q _ (hz.mono (by decide)) ho ?_ ?_
  · have ht := (Rat.cast_le (K := ℝ)).mpr A.tails_cap16
    rw [A.spoke_bill16 D,hfee,hr]
    rcases hy with hy|hy <;> rw [hy] at hQ ⊢ <;> norm_num at ht hQ ⊢ <;> linarith only [ht,hQ]
  intro σ c T e k J hn hd
  rcases A.side16 J with rfl|rfl
  · exact .inl (hc σ c T k J hn hd)
  have hE : C.exteriorBases A.long = ∅ := card_eq_zero.mp hx
  have hT := J.basic ((J.at_outer h.feasible hn).1.resolve_right fun t =>
    notMem_empty _ (hE ▸ J.option t))
  refine .inr ⟨notMem_empty _,?_⟩
  rcases hy with hy|hy
  · exact .inl (by simpa [ask16,hl.2,hs,hy] using hT)
  by_cases ht : T ∈ A.mates16
  · rw [hm,mem_singleton] at ht
    subst T
    exact .inr ⟨by simp [receive16,hl.2,hs,hy,hm],fun _ => hf hy⟩
  exact .inl (by simpa [ask16,hl.2,hs,hy] using mem_sdiff.mpr ⟨hT,ht⟩)

theorem spoke_paid16 (hl : A.Low) (hs : ¬A.single16) (hx : A.x16 = 0)
    (D : C.Primary A.short p r) (B : C.Primary A.long q r) (hsp : C.OrdinarySpoke p)
    (hI : I ⊆ A.receive16) (hn : I.Nonempty) : Nonempty (A.Core16 K P I) := by
  have hm := A.mate16 h D B
  have hr := A.spoke_price16 hl hs hx hm B.basic
  have hy : A.y16 = 2 := by
    by_contra hy
    have he : I = ∅ := subset_empty.mp
      (by simpa [receive16,hl.1,hl.2,hy] using hI : I ⊆ ∅)
    exact hn.ne_empty he
  have hsub : I ⊆ A.mates16 := by simpa [receive16,hl.2,hs,hy] using hI
  obtain ⟨R,hR,hfee,hz,ho,hc⟩ := A.spoke_ticket16 h K hy.le D hsp
  obtain ⟨hw,ho',hc'⟩ := A.partner_ticket16 h K hy p B
  refine A.make16 h hi K P I R hR X.noRequests _ ((hz.binary hw).mono (by decide)) ?_ ?_ ?_
  · intro c e he
    exact (mem_union.mp he).elim (ho c e) (fun h => .inl (ho' c e h))
  · have hp := bought_union16 (A.spokeBuy16 p r) (A.partnerBuy16 p q)
    rw [A.spoke_bill16 D,A.partner_bill16 h hy D B] at hp
    have hZ := (Rat.cast_le (K := ℝ)).mpr hp
    have ht := (Rat.cast_le (K := ℝ)).mpr A.tails_cap16
    have hi' : (1:ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hn
    rw [X.no_orders,hfee,hr,hy]
    norm_num at hZ ht ⊢
    linarith only [ht,hZ,hi']
  intro σ c T e k J hun hd
  rcases A.side16 J with rfl|rfl
  · exact .inl (hc σ c T k J hun (hd.mono_right subset_union_left))
  have hE : C.exteriorBases A.long = ∅ := card_eq_zero.mp hx
  have hT := J.basic ((J.at_outer h.feasible hun).1.resolve_right fun t =>
    notMem_empty _ (hE ▸ J.option t))
  have ht : T ∉ A.mates16 := by
    rw [hm,mem_singleton]
    rintro rfl
    exact hc' σ c hun hd
  exact .inr ⟨fun hi => ht (hsub hi),.inl
    (by simpa [ask16,hl.2,hs,hy] using mem_sdiff.mpr ⟨hT,ht⟩)⟩

theorem conditional16 (he : A.eligible16) (hl : A.Low) (hs : ¬A.single16)
    (hI : I ⊆ A.receive16) : Nonempty (A.Core16 K P I) := by
  have hx := A.noLong16 h hi (A.many16 he hs)
  obtain ⟨p,q,r,D,B,hsp,_⟩ := A.shared16 h he hs
  by_cases hy : A.y16 = 0
  · exact A.spoke_zero16 h hi K P hl hs hx hy D B hI
  rcases I.eq_empty_or_nonempty with rfl|hI'
  · have hh : A.y16 ≤ 2 := Nat.le_of_lt_succ (not_le.mp hl.1)
    exact A.spoke_unpaid16 h hi K P hl hs hx (by omega) D B hsp
  exact A.spoke_paid16 h hi K P hl hs hx D B hsp hI hI'


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
