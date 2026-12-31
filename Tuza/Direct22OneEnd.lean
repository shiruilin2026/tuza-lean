import Tuza.Direct22Free

/-! ## §22. Contacts with at most one late site and no priority recipient -/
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

theorem one_at (R : Registry L) (P : X.Plans)
    (hc : ¬Nonempty (Call X T)) (ho : OneEnd X T)
    (hs : L.ForEarly v₀) (hv : validLong X long)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) :
    ∃ x N Q, ∀ W₀ : Wire X, R.AtContact h P W₀ v₀ long T x N Q := by
  choose x hx hp hg using fun a : L.other => choose_move (R := R) (P := P) h hi hc ho hs hv a
  obtain ⟨N,Q,hn,hQ,hb⟩ := rule (P := P) (long := long) h hi hc ho hs
  have ha : T ∉ R.calls := fun ht => hc (mem_filter.mp ht).2.2
  refine ⟨x,N,Q,fun W₀ => ⟨hx,?_,?_,?_,fun hh => (hc hh).elim,?_⟩⟩
  · simpa only [massBound,ha,↓reduceIte,add_zero,volume,hp,sum_const_zero,
      Rat.cast_zero,zero_add] using hQ
  · refine ⟨fun z hl hj => (ho z hl hj).elim,?_⟩
    intro i hl he _ w s b hm hd
    rcases hm with ⟨hq,_⟩|⟨a,rfl,ht,rfl,hu⟩|⟨m,ht,hu⟩
    · exact (he hq).elim
    · right
      exact ⟨by_contra fun hr => hu (hg a W₀ w s hd hr ht),by rw [L.siteEntry];exact a.property⟩
    exact .inl (hb _ _ _ _ i hl hd m ht hu)
  · intro a _ d p r e _ J he
    exact (no_red hc (L.siteLate a) d J he).elim
  exact fun _ _ _ => ⟨fun hh => hn (.inl hh),fun _ _ _ hh => (hn hh).elim⟩

end Outside
end Registry
end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
