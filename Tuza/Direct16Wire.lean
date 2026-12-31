import Tuza.Direct16Policy
/-! ## §16. The actual §20 transfers

A priority test on the long pair in the one-two case replaces the
scarce-site transfer. Against a short book its fee is below five, so
the request is sent even in that case. -/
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

open Draft14 Draft14.Direct20

open Credits.Priority
variable (W₀ : Wire X) {w : JointDraw V} {a : C.scarceSites}
    {gates : Head16 V} {debit : Edges V → ℚ}

def wire16 := A.ask16.filter fun T => ¬A.paired16 T ∨
    ∀ z : Call X T, X.entry z.j ∈ X.shortMembers

def wireDebit16 (h : IsOptimal (triangles G) F) (T : Edges V) : ℚ :=
  if T ∈ A.wire16 then (routine (W₀.neighbor h T)).transfer else 0

def wireGate16 (h : IsOptimal (triangles G) F) : Head16 V :=
  fun T w _ => T ∉ A.wire16 ∧ (W₀.policy h).refers P w i T

variable (z : Call X T)
include h

theorem wire_iff16 (ht : T ∈ A.ask16) : T ∈ A.wire16 ↔
    ¬A.paired16 T ∨ X.entry z.j ∈ X.shortMembers := by
  rw [wire16,mem_filter,and_iff_right ht]
  exact or_congr_right ⟨fun h' => h' z,fun h' y => (Call.unique h z y) ▸ h'⟩

theorem wire_no_reg16 (hi₀ : i = z.i) : ¬X.ToRegular i T := by
  subst i
  have hh := z.joined.incidence h.feasible
  rw [←z.eq] at hh
  exact X.no_partner_regular h hh (X.further_outside (mem_filter.mp z.target).1)
    (fun he => z.off (he ▸ z.target)) z.target_meets

theorem wire_src16 (ht : T ∈ A.ask16) (hl : i ∈ late X) : i = z.i := by
  obtain ⟨e,he,hb⟩ := A.basic_at h (A.ask_local16 ht)
  obtain ⟨_,_,_,_,_,hT⟩ := C.mem_basicTriangles.mp hb
  exact z.source_unique h (mem_sdiff.mp hl).2 (not_disjoint_iff.mpr ⟨_,by rw [hT];simp,he⟩)

theorem wire_cost16 (ht : T ∈ A.wire16) :
    ((A.wireDebit16 W₀ h T : ℚ) : ℝ) = W₀.charge h T := by
  rw [wireDebit16,ite_eq_left ht,Wire.charge]

omit h in
theorem wire_owe16 (h : IsOptimal (triangles G) F) (hw : A.wire16 ⊆ W₀.U) (hi₀ : i = z.i)
    (hm : (W₀.policy h).refers P w i T) (s : Coin V) : A.wireGate16 P W₀ h T w s := by
  subst i
  exact ⟨fun ht => W₀.paid h z (hw ht) hm,hm⟩

include hi

theorem wire_scarce16 (hi₀ : i = z.i) (he : X.entry z.j = a.val) (ht : T ∈ A.ask16) :
    (routine (W₀.neighbor h T)).transfer ≤ A.limit16 T := by
  rw [W₀.price_scarce h z he]
  split
  case isFalse =>
    exact (by norm_num [routine] : (routine .protectedEnd).transfer ≤ 9).trans (A.nine16 T)
  rename_i ha
  have J : C.PriorityJoin (X.entry i) a.val z.e z.f z.r := by rw [hi₀,←he]; exact z.joined
  have hf : z.f = W₀.Y.first a := by_contra fun hh =>
    (W₀.Y.face a).blank _ J.second hh _ (J.flip.basic h.feasible)
  rw [z.eq] at ht ha ⊢
  rw [hf] at J ht ha ⊢
  by_cases hc : W₀.Y.rate a = .C3 ∨ W₀.Y.rate a = .C4
  · rw [A.expensive16 h hi J (W₀.Y.face a) (W₀.Y.row a) ht hc]
    exact (ScarceRate.short_bounds _ _).2
  by_cases hs : W₀.Y.rate a = .split
  · have hq := A.guard16 h hi J ht (ha.resolve_left (not_not.mpr hs))
    rw [hs]
    exact (by norm_num [routine,ScarceRate.shortNeighbor] :
      (routine (ScarceRate.shortNeighbor (W₀.reds a).card .split)).transfer ≤ 43/4).trans hq
  apply le_trans _ (A.nine16 _)
  cases hx : W₀.Y.rate a <;> simp [hx] at hc hs <;> norm_num [ScarceRate.shortNeighbor,routine]

theorem wire_paid16 (hi₀ : i = z.i) (ht : T ∈ A.wire16)
    (hh : ∀ w s, ¬gates T w s) (hd : debit T = (routine (W₀.neighbor h T)).transfer) :
    A.Offer16 gates debit T := by
  apply A.paid16 (wire_no_reg16 h z hi₀) hh
  rw [hd]
  have ht' := (mem_filter.mp ht).1
  rcases (A.wire_iff16 h z ht').mp ht with hp|hk
  · refine .inr ⟨hp,?_⟩
    rcases mem_union.mp z.main with hy|hs
    · rw [W₀.price_fan h z hy]
      apply le_trans _ (A.nine16 _)
      split <;> norm_num [routine]
    rcases mem_union.mp hs with ha|hk
    · exact A.wire_scarce16 h hi W₀ z hi₀ (a := ⟨_,ha⟩) rfl ht'
    rw [W₀.price_K h z hk]
    apply le_trans _ (A.nine16 _)
    split <;> norm_num [routine]
  left
  rw [W₀.price_K h z hk]
  split <;> norm_num [routine]

theorem wire_unpaid16 (hi₀ : i = z.i) (ht : T ∈ A.ask16) (hu : T ∉ A.wire16)
    (hh : ∀ w s, gates T w s → (W₀.policy h).refers P w i T) (hd : debit T = 0) :
    A.Offer16 gates debit T := by
  have hn := wire_no_reg16 h z hi₀
  rw [A.wire_iff16 h z ht] at hu
  push Not at hu
  have J := z.joined
  have hl := z.source
  rw [←hi₀] at J hl
  obtain ⟨hp,hk⟩ := hu
  rw [z.eq] at ht hp hn hh hd ⊢
  apply A.reverse_offer16 h J hn hd
  exact fun w s hs => A.paired_refers16 h hi P (W₀.policy h) J ht hp hl hk
    (hh w s hs)


theorem wire_offer16 (hl : i ∈ late X) (ht : T ∈ A.ask16) (H : Nonempty (Call X T)) :
    A.Offer16 (A.wireGate16 P W₀ h) (A.wireDebit16 W₀ h) T := by
  obtain ⟨z⟩ := H
  have he := A.wire_src16 h z ht hl
  by_cases hp : T ∈ A.wire16
  · exact A.wire_paid16 h hi W₀ z he hp (fun _ _ hm => hm.1 hp) (ite_eq_left hp)
  exact A.wire_unpaid16 h hi P W₀ z he ht hp (fun _ _ hm => hm.2) (ite_eq_right hp)

theorem wire_c4 (hl : i ∈ late X) (hw : A.wire16 ⊆ W₀.U)
    (J : C.PriorityJoin a.val (X.entry i) g f r) (hr : W₀.Y.rate a = .C4)
    (ht : {g,f,r} ∈ A.ask16 ∨ {g,f,r} ∈ A.receive16) : r ∈ W₀.reds a := by
  rw [insert_comm] at ht
  obtain ⟨ha,hp⟩ := A.urgent16 h hi (W₀.policy h) J.flip (a := a) rfl (.inr hr) ht
  obtain ⟨j,hj⟩ := (X.mem _).mp J.left
  have hm : X.entry j ∈ X.mainGroup :=
    mem_union_right _ (mem_union_left _ (hj.symm ▸ a.property))
  let y : Call X {f,g,r} :=
    ⟨i,j,f,g,r,hl,(in_team X).mpr hm,by rw [hj]; exact J.flip,rfl⟩
  exact W₀.marked h y (hw (mem_filter.mpr ⟨ha,.inl hp⟩)) (a := a) hj
    (.inl (by rw [hr]; decide))


end MultipleRow
end RegularIndex

end
end Tuza.ColorPlan
