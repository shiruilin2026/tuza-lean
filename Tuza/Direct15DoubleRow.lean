import Tuza.Direct15Available

/-! # §§15 and 17. The fixed local descriptions -/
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
open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}

open Direct15

variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs) (K : C.BlockKit)
    (P : X.Plans) (W₀ : Wire X) (μ : Moves V)
    {x y z : V} {q : Sym2 V}

/-- Skip the one issued contact that is retained unconditionally in
the all-marked case. -/
def active2 (X : C.RegularIndex) (i : Fin (singleCount F)) (f r : Sym2 V) (T : Edges V) :=
  contactLate X i f T ∧ (r ∈ T → ¬C.MarkedAdditions (X.entry i) f)

def eligible2 (X : C.RegularIndex) (i : Fin (singleCount F)) (f r : Sym2 V) :=
  ∀ T, active2 X i f r T → ∀ j g t, C.PriorityJoin (X.entry i) (X.entry j) f g t →
    T = {f,g,t} → X.AddedReceiver i f t ∧ ¬ C.Dispensable (X.entry j) T

include h hi in
theorem eligible_double (he : X.entry i = tri x y z) (A : C.MultipleLengths x y z)
    (B : C.Primary s(x,z) a r) (ha : C.OrdinarySpoke a) : eligible2 X i s(y,z) r := by
  rintro T ht j g t J rfl
  have hh : r = t → ¬ C.MarkedAdditions (X.entry i) s(y,z) := fun h => ht.2 (by simp [h])
  obtain ⟨_,_,A'⟩ := double_spoke h A B ha
  rw [←he] at A'
  exact ⟨double_receiver h he A B ha hh, by rw [insert_comm]; exact indispensable h hi A' J hh⟩

def long2 (ha : eligible2 X i f r) : Description X i where
  port T := if ht : active2 X i f r T then .double f ht.1 (ha T ht) else .closed
  paired := False
  off h := h.elim
  prep L M _ := L.ask M ∅ (X.entry i) f

def in2 (X : C.RegularIndex) (i : Fin (singleCount F)) (f r : Sym2 V) (μ : Moves V) :=
  univ.filter fun T => active2 X i f r T ∧ ¬priority X i T f (μ T) false

def allow2 : Allow V := fun _ t => t.val < 39

omit [DecidableEq V] [Fintype V] in
theorem fair2 (I : Finset (Edges V)) : Fair I allow2 := by
  intro T _
  unfold allow2
  rw [below (by decide)]
  norm_num

include h in
theorem in2_late : LateInbox X (in2 X i f r μ) i := by
  intro T ht
  obtain ⟨j,hj,g,t,J,rfl⟩ := (mem_filter.mp ht).2.1.1
  exact ⟨j,hj,fun he => (J.common h.feasible).ne (congrArg X.entry he.symm),
    not_disjoint_iff.mpr ⟨_,by simp,J.second⟩⟩

theorem double_zero (ha : eligible2 X i f r)
    (hleg : ∀ T, ((long2 ha).port T).legal (μ T)) : movesCost μ = 0 := by
  apply none15
  intro T
  have ht := hleg T
  simp only [long2] at ht
  split at ht
  · exact ht.1
  exact ht


include hi in
theorem available2 (hl : i ∈ late X)
    (he : X.entry i = tri x y z) (A : C.MultipleLengths x y z)
    (hg : C.fullTriangles s(x,y) = ∅) (B : C.Primary s(x,z) a r)
    (ha : C.OrdinarySpoke a) (hb : (C.baseTriangles s(x,z)).card = 2) :
    Available h K P i := by
  have ok := eligible_double h hi he A B ha
  refine ⟨long2 ok,?_⟩
  intro W E μ v₀ long _ hi' hL hs hp hleg
  let I := in2 X i s(y,z) r μ
  obtain ⟨R⟩ := receipt2 h hi W.L W.M X P X.short_external I allow2 he A hg B ha hb (fair2 I)
  refine ⟨omit2 R,85 - X.totalOrders P R.orders - (W.L.pay W.M ∅ (X.entry i) s(y,z) : ℝ),
    R.orders,R.pay K,?_,?_,fun he => (hi'.mp he).elim,fun _ _ _ _ _ ha => ha.1,?_,?_⟩
  · rw [double_zero μ ok hleg]
    change _ + _ + (W.L.pay W.M ∅ (X.entry i) s(y,z) : ℝ) + 0 ≤ _
    linarith
  · intro w s b T ha hr
    obtain ⟨rfl,_,_,_,hq⟩ := ha
    exact (hq.resolve_right fun hh => hh.1 hr).2
  · intro _ w s b T hh hr hd
    have hp' : W.L.ask W.M ∅ (X.entry i) s(y,z) ⊆ (W.policy h).pre := hp.trans subset_union_left
    have hw : hasLater X i T := by
      rcases hd with hd|hd
      · have hx := Receipt2.resolved h hi (R := R) (D := W.policy h)
          he A B ha hl (in2_late h μ) hp' hd hL (hs _) hh
        exact later15 (hx.resolve_left fun he => hr he.1).2
      exact hd
    obtain ⟨_,_,_,hopen,hq⟩ := hh
    obtain ⟨_,j,_,hn,g,t,J,he',hq⟩ := hq.resolve_left fun hh => hr hh.1
    have hj := located15 h hw he' J hn
    have ht : active2 X i s(y,z) r T := ⟨⟨j,hj,g,t,J,he'⟩,hopen⟩
    have hg := hleg T
    simp only [long2,dite_eq_left ht,Port.legal] at hg
    refine ⟨by simp [long2,ht,Port.active],?_⟩
    intro hg'
    rcases hq with hk|⟨hc,hc'⟩|⟨hc,hc'⟩
    · exact not_short (.inl hj) (W.L.ask_sub W.M ∅ hk)
    · have hh := hg.2.resolve_left (mem_filter.mp hc).2.2
      exact not_lt.mpr (hh w s hg') hc'
    have hp : priority X i T s(y,z) (μ T) false := by_contra fun hn => hc
      (mem_filter.mpr ⟨mem_univ T,ht,hn⟩)
    exact lt_asymm hc' (hp j hj g t J he' w s hg').1
  intro z' p r' e hz J _ w s hh
  exact (Receipt2.no_c4 h hi he A B ha hz J hh).elim

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

