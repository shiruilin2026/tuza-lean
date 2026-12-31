import Tuza.Direct22Deal
import Tuza.Direct16Giant

/-! ## §22. Compatibility with an ask or an intake of §16 -/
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


open Draft14 Draft14.Direct20 Draft19
namespace Groups
open Credits.Priority (key)
open Tuza.Requests (Offer)
variable {o o' : Offer} {q : ℚ} {t d k u l' n : Sym2 V}
    {i' : Fin (singleCount F)} {w : JointDraw V} {s : Coin V}
    {E : Finset (Fin (singleCount F))} {N : Edges V → Tuza.Requests.Neighbor}
    {W₀ : Wire X} {long : Fin (singleCount F) → Edges V → Prop}
    {v₀ : JointDraw V → Supply F}



open MultipleRow

namespace Stage16

theorem transfer {A : Port X i T} {B : Port X i' T} {q : ℚ}
    (ha : A.legal (paid q)) (hb : B.legal (received q)) : Deal A B := by
  exact ⟨_,_,ha,hb,by simp [paid,received],fun _ _ => .inr trivial⟩

theorem compare {A : Port X i T} {B : Port X i' T} (hne : f ≠ g)
    (ha : A.legal (wins f g)) (hb : B.legal (wins g f)) : Deal A B := by
  refine ⟨_,_,ha,hb,by simp [wins],fun w _ => ?_⟩
  exact lt_or_gt_of_ne (fun he => hne.symm (Credits.Priority.key_injective w.1 he))

theorem quote_cut (o : Offer) (hn : ¬X.ToRegular i T) :
    (belowAt T o.units).quote X i T o := by
  have hu : o.units ≤ 72 := by cases o <;> decide
  have hh : chance16 (belowAt T o.units).gate = (o.units : ℚ) / 72 := by
    change chance16 (subset16 T (fun t => t.val < o.units)) = _
    rw [subset_mean16,below hu]
    norm_num
  rw [Move.quote,hh]
  simp [designationFee,hn,belowAt,Offer.price]
  linarith

theorem quote_wins (hn : ¬X.ToRegular i T) (hne : f ≠ g) (hc : 9 ≤ o.price) :
    (wins f g).quote X i T o := by
  have hh : chance16 (wins f g).gate = 1/2 := compare_price16 hne.symm
  rw [Move.quote,hh]
  norm_num [wins,designationFee,hn]
  exact hc

theorem quote_paid (hn : ¬X.ToRegular i T) : (paid (39/4)).quote X i T .relaxed := by
  have hh : chance16 (paid (V := V) (39/4)).gate = 0 := noGate16 (fun _ _ => id)
  rw [Move.quote,hh]
  norm_num [paid,designationFee,hn,Offer.price,Offer.units]

variable (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
include J h

theorem outside (hl : i' ∈ late X) : ¬X.ToRegular i {f,g,r} :=
  X.no_partner_regular h (J.incidence h.feasible) (late_outside X hl)
    (fun he => (J.common h.feasible).ne (congrArg X.entry he.symm))
    (X.incident_meets (partner J h.feasible))

theorem edge (ht : contactLate X i' e {f,g,r}) : e = g := by
  obtain ⟨_,_,_,_,U,he⟩ := ht
  exact X.join_right h J U.first (by rw [he];simp)

theorem prior {giant : Bool} (hw : giant = true → Shared X i' g r) :
    priority X i' {f,g,r} g (wins g f) giant := by
  intro j _ q t U he w s ht
  have he'' : ({f,g,r} : Edges V) = {q,g,t} := he.trans (insert_comm _ _ _)
  obtain ⟨hs,rfl⟩ := X.join_owner h J U.flip he''
  obtain rfl := X.entry.injective hs
  obtain rfl := (J.flip.fixed_contact h U).2
  exact ⟨ht,fun hg => .inr (hw hg)⟩

theorem special (H : Exceptional C (X.entry i') e t q)
    (ht : {f,g,r} ∈ Direct17.special C e t) : e = g ∧ t = r := by
  obtain ⟨_,_,_,_,_,_,_,A,_,_,ho,_⟩ := H.exists_data
  obtain ⟨hb,hm,_⟩ := mem_filter.mp ht
  obtain ⟨_,_,_,_,_,he⟩ := C.mem_basicTriangles.mp hb
  refine ⟨X.join_right h J A.first (by rw [he];simp),?_⟩
  rw [mem_insert,mem_insert,mem_singleton] at hm
  exact (hm.resolve_left (ne_of_mem_of_not_mem
    (mem_union_left _ (IsFeasible.single_sub J.left J.first)) ho).symm).resolve_left
    (ne_of_mem_of_not_mem (mem_union_left _ (IsFeasible.single_sub J.right J.second)) ho).symm

include hi
theorem no_special (D : Intake16 C (X.entry i) f r) (H : Exceptional C (X.entry i') e t q)
    (ht : {f,g,r} ∈ Direct17.special C e t) : False := by
  obtain ⟨rfl,rfl⟩ := special h J H ht
  obtain ⟨_,_,_,_,_,_,_,A,U,Z,ho,_⟩ := H.exists_data
  have G' := (A.shared_R h hi U Z (J.flip.common h.feasible) ho).geometry
  obtain ⟨k,hd|hd⟩ := D
  · exact G'.noDouble _ hd
  exact G'.noHigh _ hd

variable (A : X.MultipleRow i) (ha : A.eligible16) (hl : i ∈ late X) (hl' : i' ∈ late X)
    {B : Port X i' {f,g,r}}
include hl hl'
theorem ask (ht : {f,g,r} ∈ A.ask16) (hb : B.active) :
    Deal (.ask A ha ht) B := by
  have hni := outside h J hl'
  have hnj := outside h J.flip hl
  rw [insert_comm] at hnj
  have hne : f ≠ g := fun he => disjoint_left.mp (J.separate h.feasible)
    J.first (he.symm ▸ J.second)
  have hprio : (wins f g).ask A {f,g,r} := by
    unfold Move.ask
    exact A.compare_offer16 h J hni rfl (fun _ _ h' => h')
  cases B with
  | closed => exact False.elim hb
  | quote o D _ =>
    by_cases hc : o.price < 9
    · refine ⟨aboveAt {f,g,r} o.units,belowAt {f,g,r} o.units,?_,quote_cut _ hnj,
        by simp [aboveAt,belowAt],fun w s => ?_⟩
      · change (aboveAt {f,g,r} o.units).ask A _
        unfold Move.ask
        refine A.duty_offer16 h hi J ht D hni rfl ?_
        intro w s hs
        rw [ite_eq_left hc]
        exact hs
      exact le_or_gt _ _
    exact compare hne hprio (quote_wins hnj hne.symm (not_lt.mp hc))
  | ask A' _ ht' =>
    refine compare hne hprio ?_
    change (wins g f).ask A' {f,g,r}
    rw [insert_comm] at hnj ⊢
    unfold Move.ask
    exact A'.compare_offer16 h J.flip hnj rfl (fun _ _ h' => h')
  | intake A' _ ht' =>
    refine transfer (q := 39/4) ?_ (.inl le_rfl)
    change (paid (39/4) : Move V).ask A {f,g,r}
    unfold Move.ask
    exact A.pay_receive16 h hi A' (fun hh => (J.common h.feasible).ne
      (congrArg X.entry hh)) ht ht' hni (fun _ _ => id) le_rfl
  | special e t q H hT =>
    refine compare hne hprio ?_
    change (wins g f).exceptional X i' {f,g,r} q
    exact .inl ⟨by simp [wins,hnj],(compare_price16 hne).le⟩
  | spare hd _ =>
    refine transfer (q := 39/4) ?_ (.inl le_rfl)
    change (paid (39/4) : Move V).ask A {f,g,r}
    unfold Move.ask
    exact A.pay_guard16 h hi J ht hd hni (fun _ _ => id) le_rfl
  | giant z U hT =>
    obtain rfl := edge h J hT
    by_cases hp : A.paired16 {f,z,r}
    · refine compare hne hprio (.inr ⟨rfl,prior h J ?_⟩)
      intro _ _ _ _ _ _ _ _ _ _ B Z _
      exact A.giant16 h hi J hp B Z
    refine transfer (q := 17/2) ?_ (.inl le_rfl)
    change (paid (17/2) : Move V).ask A {f,z,r}
    unfold Move.ask
    exact A.paid_limit16 hni (fun _ _ => id) (by norm_num [paid]) hp
  | double z hT _ =>
    obtain rfl := edge h J hT
    exact compare hne hprio ⟨rfl,.inl (prior h J (by simp))⟩

omit hl' in
theorem intake (ht : {f,g,r} ∈ A.receive16) (hb : B.active) :
    Deal (.intake A ha ht) B := by
  have hnj := outside h J.flip hl
  rw [insert_comm] at hnj
  have D := A.intake16 h hi J ht
  cases B with
  | closed => exact False.elim hb
  | quote o H _ =>
    obtain rfl := D.duty h hi J H
    apply Deal.swap
    exact transfer (q := 39/4) (quote_paid hnj) (.inl le_rfl)
  | ask A' _ ht' =>
    apply Deal.swap
    refine transfer (q := 39/4) ?_ (.inl le_rfl)
    change (paid (39/4) : Move V).ask A' {f,g,r}
    unfold Move.ask
    exact A'.pay_receive16 h hi A (fun hh => (J.common h.feasible).ne
      (congrArg X.entry hh.symm)) ht' ht hnj (fun _ _ => id) le_rfl
  | intake A' _ ht' =>
    rw [insert_comm] at ht'
    exact (D.not_intake h hi J (A'.intake16 h hi J.flip ht')).elim
  | special e t q H hT => exact (no_special h hi J D H hT).elim
  | spare hd _ => exact (D.indispensable h hi J hd).elim
  | giant z U hT =>
    obtain rfl := edge h J hT
    exact (D.no_giant h hi J X rfl U).elim
  | double z hT H =>
    obtain rfl := edge h J hT
    exact (D.no_added h hi J (H _ _ _ J.flip (insert_comm _ _ _)).1).elim

end Stage16

theorem deal16 (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {A : Port X i T} {B : Port X i' T} (hl : i ∈ late X) (hl' : i' ∈ late X)
    (J : C.PriorityJoin (X.entry i) (X.entry i') f g r)
    (he : T = {f,g,r}) (hA : A.is16) (hb : B.active) : Deal A B := by
  subst T
  cases A with
  | ask A ha ht => exact Stage16.ask h hi J A ha hl hl' ht hb
  | intake A ha ht => exact Stage16.intake h hi J A ha hl ht hb
  | _ => exact False.elim hA

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22

