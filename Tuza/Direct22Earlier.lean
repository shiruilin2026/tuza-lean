import Tuza.Direct22Outside

/-! ## §22. A single designation opposite the early list -/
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
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {L : Groups X}

open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}

namespace Registry

variable {R : Registry L} {P : X.Plans} {W₀ : Wire X} {v₀ : JointDraw V → Supply F}
    {long : Fin (singleCount F) → Edges V → Prop}
namespace Outside
variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable (hc : ¬Nonempty (Call X T)) (ho : OneEnd X T)
    (hs : L.ForEarly v₀) (hv : validLong X long)
    (hl : i ∈ late X) (hj : i' ∉ late X)
    (J₀ : C.PriorityJoin (X.entry i) (X.entry i') f g r) (he : T = {f,g,r})

include h hi hc hs hv hl hj J₀ he
theorem move (hm : X.entry i ∈ L.other) {A : Port X i T} (ha : A.active) :
    ∃ x : Move V, A.legal x ∧ x.fee = 0 ∧
      ∀ (W₀ : Wire X) w s, (W₀.policy h).owed P v₀ long w s i T true →
        ¬ X.ToRegular i T → x.gate w s := by
  by_cases hd : i' ∈ early X ∧ long i' T
  · have hM := long_side h hv J₀ he hd.2
    obtain ⟨x,hx,hp,hg⟩ := match14 h hi hl hd.1 J₀ he ha hM
    refine ⟨x,hx,hp,?_⟩
    intro W₀ w s ho hn
    obtain ⟨_,hu⟩ := owes_early h hc hl hj J₀ he hn ho
    rw [assigned,ite_eq_left hd.2] at hu
    apply hg
    exact hs.2.1 _ hl hm f _ hd.1 g r J₀ hM w s (he ▸ hu.2)
  refine ⟨blank,A.blank_legal h hi,rfl,?_⟩
  intro W₀ w s ho hn
  obtain ⟨hi',hu⟩ := owes_early h hc hl hj J₀ he hn ho
  rw [assigned,ite_eq_right (show ¬long i' T from fun hh => hd ⟨hi',hh⟩)] at hu
  contradiction

omit hv in
theorem send (ht : L.sent T) :
    ∃ (N : Tuza.Requests.Neighbor) (Q : X.Orders), ¬needsE N ∧
      (∀ m : Mode, X.totalOrders P Q ≤ ((m.rule N).transfer : ℝ)) ∧
      ∀ (W₀ : Wire X) w s b (m : Mode), (W₀.policy h).owed P v₀ long w s i T b →
        ¬(m.rule N).policy.granted b (s T) → X.ToRegular i T ∧ X.fulfills i T Q b := by
  by_cases hn : X.ToRegular i T
  · obtain ⟨Q,hQ,hq⟩ := X.designation_order h hi P i T true
    have hp : X.totalOrders P Q ≤ 9 := by simpa [designationFee,hn] using hQ
    refine ⟨.regular true,Q,by simp [needsE],?_,fun _ _ _ b _ _ _ => ⟨hn,hq b (.inl rfl)⟩⟩
    intro m
    refine hp.trans ?_
    cases m <;> norm_num [Mode.rule,restricted,Tuza.Requests.remaining,routine]
  by_cases hd : long i' T
  · refine ⟨.longM,X.noRequests,by simp [needsE],?_,?_⟩
    · intro m
      rw [X.no_orders]
      cases m <;> norm_num [Mode.rule,restricted,Tuza.Requests.remaining,routine]
    intro W₀ w s b m ho hg
    obtain ⟨hi',hu⟩ := owes_early h hc hl hj J₀ he hn ho
    rw [assigned,ite_eq_left hd] at hu
    obtain ⟨rfl,hu⟩ := hu
    have hm : (s T).val < 36 := by
      subst T
      exact hs.2.2 _ hi' _ hl f g r J₀ ht w s hu
    apply False.elim (hg _)
    cases m <;> simp [Mode.rule,restricted,Tuza.Requests.remaining,routine,Policy.granted,
      Policy.portion] <;> omega
  refine ⟨.ordinary,X.noRequests,by simp [needsE],?_,?_⟩
  · intro m
    rw [X.no_orders]
    cases m <;> norm_num [Mode.rule,restricted,Tuza.Requests.remaining,routine]
  intro W₀ w s b m ho hg
  obtain ⟨_,hu⟩ := owes_early h hc hl hj J₀ he hn ho
  rw [assigned,ite_eq_right hd] at hu
  subst b
  cases m <;> exact (hg rfl).elim

end Outside
end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
