import Tuza.Direct15Deal
import Tuza.Direct22Description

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

theorem later15 {permit : Prop} {π : Order V}
    (H : otherLate X i f T π permit) : hasLater X i T := by
  obtain ⟨j,hj,hn,g,t,rfl,J,_⟩ := H
  exact ⟨j,hj,hn,not_disjoint_iff.mpr ⟨_,by simp,J.second⟩⟩

include h in
theorem located15 (hl : hasLater X i T) (he : T = {f,g,r})
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r) (hne : i' ≠ i) : i' ∈ late X := by
  subst T
  obtain ⟨j,hj,hn,hm⟩ := hl
  exact (X.other_unique h (J.incidence h.feasible) hm hn
    (X.incident_meets (partner J h.feasible)) hne) ▸ hj

theorem prep15 (hp : (W₀.L.ask W₀.M ∅ (X.entry i) f) ⊆ W₀.pre) :
    W₀.L.ask W₀.M ∅ (X.entry i) f ⊆ (W₀.policy h).pre :=
  hp.trans subset_union_left

omit [DecidableEq V] in
theorem none15 (hp : ∀ T, (μ T).fee = 0) : movesCost μ = 0 := by
  simp [movesCost,hp]

def paired17 (X : C.RegularIndex) (i : Fin (singleCount F)) : Description X i :=
  ⟨fun _ => .closed,True,fun _ _ => id,fun _ _ _ => ∅⟩

include hi in
theorem availableP (hl : i ∈ late X) (A : C.ThirdGrowth (X.entry i) f g m r)
    (H : C.SideBase (X.entry i) f m a d t) (ho : t ∉ extended G F) (hn : t ≠ r)
    (hJ : (C.fullTriangles f \ C.basicTriangles f).Nonempty) :
    Available h K P i := by
  refine ⟨paired17 X i,?_⟩
  intro W E μ v₀ long hE hi' _ _ _ hleg
  have hm : i ∈ E := hi'.mpr trivial
  obtain ⟨R⟩ := Pair.on_long X h hi P (early X) E A H ho hn hJ
  refine ⟨Pair.omitP R,337/4 - X.totalOrders P R.orders,R.orders,
    R.pay K,?_,?_,fun _ _ _ _ _ hh => ⟨f,g,r,R,hh⟩,
    fun hn => (hn hm).elim,fun hn => (hn hm).elim,?_⟩
  · rw [none15 μ (fun T => hleg T)]
    simp [prepCost,Description.list,paired17]
    norm_num
  · intro w s b T ha hr
    exact (ha.2.2.2.resolve_right fun hn => hn.1 hr).2
  intro z p r' e _ J _ w s ha
  exact (Pair.no_scarce h hE hl J ha).elim

def inU (μ : Moves V) : Finset (Edges V) := univ.filter fun T => min (μ T).fee 0 < 0

def longU (H : X.GiantLong i f) : Description X i where
  port T := if ht : contactLate X i f T then .giant f H ht else .closed
  paired := False
  off h := h.elim
  prep L M y := preK L M X i f (univ.filter fun T => y T < 0)

theorem receives15 (H : X.GiantLong i f)
    (hleg : ∀ T, ((longU H).port T).legal (μ T)) :
    movesCost μ ≤ -Direct15.transfer (inU μ) := by
  have hh (T) : (μ T).fee ≤ -(17/2) ∨ (μ T).fee = 0 := by
    have ht := hleg T
    unfold longU at ht
    simp only at ht
    split at ht
    · exact ht.imp_right And.left
    exact .inr ht
  have hn (T) : (μ T).fee ≤ 0 := (hh T).elim (fun h => h.trans (by norm_num)) Eq.le
  unfold Direct15.transfer
  split
  · rename_i ha
    obtain ⟨T,hT⟩ := ha
    have ht : (μ T).fee < 0 := by simpa [inU] using hT
    have hq := (hh T).resolve_right ht.ne
    have hsum : ∑ W, (μ W).fee ≤ -(17/2) := by
      apply le_trans _ hq
      simpa using (single_le_sum (f := fun W => -(μ W).fee)
        (fun W _ => neg_nonneg.mpr (hn W)) (mem_univ T))
    unfold movesCost
    simpa using (Rat.cast_le (K := ℝ)).mpr hsum
  unfold movesCost
  rw [neg_zero]
  exact_mod_cast (sum_nonpos (s := univ) (fun T _ => hn T))

theorem priority_longU (H : X.GiantLong i f)
    (hleg : ∀ T, ((longU H).port T).legal (μ T))
    (he : inU μ = ∅) (ht : contactLate X i f T) :
    ((longU H).port T).active ∧ priority X i T f (μ T) true := by
  have h₁ := hleg T
  simp only [longU,dite_eq_left ht,Port.active,Port.legal] at h₁ ⊢
  refine ⟨trivial,(h₁.resolve_left ?_).2⟩
  intro hq
  have hh : T ∈ inU μ := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
    (min_le_left _ _) (lt_of_le_of_lt hq (by norm_num))⟩
  exact notMem_empty _ (he ▸ hh)

include hi in
theorem availableU (hl : i ∈ late X) (H : X.GiantLong i f) :
    Available h K P i := by
  refine ⟨longU H,?_⟩
  intro W E μ v₀ long _ hi' hL hs hp hleg
  obtain ⟨R⟩ := receiptU.{v,v} h hi W.L W.M X P X.short_external (inU μ) H
  refine ⟨omitU R,86 + Direct15.transfer (inU μ) - X.totalOrders P R.orders -
    debitK W.L W.M X i f (inU μ),R.orders,R.pay K,?_,?_,
    fun he => (hi'.mp he).elim,fun _ _ _ _ _ ha => ha.1,?_,?_⟩
  · change _ + _ + debitK W.L W.M X i f (inU μ) + _ ≤ _
    linarith only [receives15 μ H hleg]
  · intro w s b T ha hr
    obtain ⟨rfl,_,_,_,hq⟩ := ha
    exact (hq.resolve_right fun hh => hh.1 hr).2
  · intro _ w s b T ha hr hd
    have hp' : preK W.L W.M X i f (inU μ) ⊆ (W.policy h).pre := hp.trans subset_union_left
    have hw : hasLater X i T := by
      rcases hd with hd|hd
      · have hx := ReceiptU.resolved h hi (R := R) (D := W.policy h) H hl hp' hd hL (hs _) ha
        exact later15 (hx.resolve_left fun hh => hr hh.1).2.2
      exact hd
    obtain ⟨_,he,_,_,hq⟩ := ha
    obtain ⟨_,j,g,t,rfl,B⟩ := hq.resolve_left fun hh => hr hh.1
    have hj := located15 h hw rfl B.join B.other.symm
    have ht : contactLate X i f {f,g,t} := ⟨j,hj,g,t,B.join,rfl⟩
    obtain ⟨ha,hq⟩ := priority_longU μ H hleg he ht
    refine ⟨ha,?_⟩
    intro hg
    obtain ⟨hw,he⟩ := hq j hj g t B.join rfl w s hg
    have hk : X.entry j ∉ W.L.ask W.M ∅ (X.entry i) f :=
      fun hh => not_short (.inl hj) (W.L.ask_sub W.M ∅ hh)
    rcases he rfl with hu|hu
    · exact lt_asymm hw (B.prior hk (.inr (.inr hu)))
    exact lt_asymm hw (B.shared hk (fun A Z hh => hu _ _ _ _ _ _ _ _ _ A Z hh))
  intro z p r' e hz J _ w s ha
  exact (ReceiptU.no_c4 h hi H hz J ha).elim

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

