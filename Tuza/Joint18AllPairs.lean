import Tuza.Joint18Pair

/-! # Two individual purchases and one short request without recursive tests -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}

namespace TicketSheet
open JointBill
variable (A : C.TicketSheet J) (U : A.Reserve) {j k : J} (h : IsOptimal (triangles G) F)
    (R : C.RequestPair r u w v z)
    (H : (A.row j).PairedAt r u w v) (K : (A.row k).PairedAt r w u z)

include h H in
theorem retained_price (hj : A.alone h.feasible U j) :
    72 * mass (A.retainedUse h.feasible U j true) +
    44 * mass (A.retainedUse h.feasible U j false) + 29/8 = A.requestRate h.feasible U j := by
  obtain ⟨_,_,hh⟩ := H.side
  have hp : mass (A.row j).active = 1/4 := hh.mass_addition h.feasible
  rw [A.individual_charge h.feasible U _ hj]
  unfold rebate
  linarith only [A.after_cancel h.feasible U j hj true,A.after_cancel h.feasible U j hj false,hp]

include h R H K

theorem both_individual (hj : A.alone h.feasible U j) (hk : A.alone h.feasible U k) :
    ∃ Y, A.PairPaid h.feasible U j k r u w Y := by
  obtain ⟨e,he,hf⟩ := H.common
  obtain ⟨f,hg,hp⟩ := K.common
  rw [tri_swap_last] at hg
  let E := A.retainedUse h.feasible U j
  let D := A.retainedUse h.feasible U k
  let Q := fun c => (joint r u w c ∧ ¬(A.row j).active c) ∧ ¬(A.row k).active c
  have hE := (A.retained_reads h.feasible U j hj).mono (by decide : 18 ≤ 21)
  have hD := (A.retained_reads h.feasible U k hk).mono (by decide : 18 ≤ 21)
  have hQ : Cut.Reads 21 Q :=
    (((joint_reads r u w).pair (use_reads (A.row j)) (fun a b => a ∧ ¬b)).pair
      (use_reads (A.row k)) (fun a b => a ∧ ¬b)).mono (by decide)
  let Y := (event C E e hE).plus (event C D f hD)
  let Z := Y.plus (event C (fun _ => Q) e hQ)
  have fst (b σ c) (hx : E b c) : e ∈ Z.edges b σ c :=
    mem_union_left _ (mem_union_left _ (event_has C E e hE σ (b := b) (c := c) hx))
  have snd (b σ c) (hx : D b c) : f ∈ Z.edges b σ c :=
    mem_union_left _ (mem_union_right _ (event_has C D f hD σ (b := b) (c := c) hx))
  refine ⟨Z,⟨(by change 3 ≤ 3; exact le_rfl),?_,?_,?_,?_⟩⟩
  · obtain ⟨_,_,hl⟩ := H.side
    obtain ⟨_,_,hr⟩ := K.side
    have hq : mass Q = 1/16 := R.neither h hl hr
    have ht := A.retained_price U h H hj
    have ht' := A.retained_price U h K hk
    change _ + (29/8:ℚ) = _ at ht ht'
    change (72 * mass (E true) + 44 * mass (E false)) +
        (72 * mass (D true) + 44 * mass (D false)) +
        (event C (fun _ => Q) e hQ).price ≤ _
    rw [always_price,hq]
    unfold E D
    linarith only [ht,ht']
  · intro b σ c hh
    by_cases he' : (A.row j).active c
    · exact not_disjoint_iff.mpr ⟨e,he,fst b σ c
        ⟨he',fun hw => (A.waive_pair h.feasible U j H hj hw).2.1 hh⟩⟩
    by_cases hf' : (A.row k).active c
    · exact not_disjoint_iff.mpr ⟨f,hg,snd b σ c
        ⟨hf',fun hw => (A.waive_pair h.feasible U k K hk hw).2.1
          (by rw [joint_swap]; exact hh)⟩⟩
    exact not_disjoint_iff.mpr ⟨e,he,mem_union_right _
      (event_has C (fun _ => Q) e hQ σ (b := b) (c := c) ⟨⟨hh,he'⟩,hf'⟩)⟩
  · exact fun b σ c => A.individual_base h.feasible U hj hf (fst b σ c)
  exact fun b σ c => A.individual_base h.feasible U hk hp (snd b σ c)

/-- The register chooses each mode locally. The choice remains compatible
with either outcome at the other base. -/
theorem pair_payment : ∃ Y, A.PairPaid h.feasible U j k r u w Y := by
  by_cases hj : A.alone h.feasible U j
  · by_cases hk : A.alone h.feasible U k
    · exact A.both_individual U h R H K hj hk
    exact A.mixed_payment U h R H K hj hk
  by_cases hk : A.alone h.feasible U k
  · obtain ⟨Y,hY⟩ := A.mixed_payment U h R.swap K H hk hj
    exact ⟨Y,hY.swap⟩
  exact A.both_collective U h R H K hj hk

end TicketSheet

end
end Tuza.ColorPlan

