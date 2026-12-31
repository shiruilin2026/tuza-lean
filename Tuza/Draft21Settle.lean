import Tuza.Draft21Register
import Tuza.Draft22Bases

/-! §21 into §22. The witnesses used at the two-singleton sites are
safe under the simultaneous switches.  Outside the family, the only
basic permissions still required are precisely the complementary
heads events. -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {T : Edges V} {e f r : Sym2 V} (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
  {K : C.BlockKit} {X : C.RegularIndex} {B : Finset (Fin (singleCount F))}

namespace DraftFamily
variable (A : X.DraftFamily K B) {i j : B}


variable {J : Type*} [Fintype J] {D : C.TicketSheet J}
namespace Permissions
variable {A} (P : A.Permissions)

structure Settled (D : C.TicketSheet J) (U : D.Reserve)
    (Y : Draw (ContactIndex V) → C.MarkBuy)
    (u : Draw (ContactIndex V) → C.MarkTally) : Prop where
  localCount : ∀ s, C.MarkBound (Y s) (u s) 21 (3 * B.card)
  net : (𝔼 s, C.tallyWeight (u s)) + (↑A.Fee : ℝ) + (∑ i, (P.unused i : ℝ)) ≤ 86 * B.card
  protected_hits : ∀ i b σ c s T e k, C.Incidence (X.entry (i : B)) T e k →
    (¬ C.Dispensable (X.entry i) T ∨ k ∉ extended G F) →
    ¬K.secured b σ c T → D.safe U (Y s) b σ c T ∨
    (∃ j, T = (D.row j).contact ∧ (D.row j).required b c) ∨
      (b = true ∧ A.Boundary i T ∧ ¬P.gate i T true s)

theorem Settled.cost {P : A.Permissions} {U : D.Reserve}
    {Y : Draw (ContactIndex V) → C.MarkBuy} {u : Draw (ContactIndex V) → C.MarkTally}
    (H : P.Settled D U Y u) :
    (𝔼 s, C.tallyWeight (u s)) + (↑A.Fee : ℝ) ≤ 86 * B.card :=
  (le_add_of_nonneg_right (sum_nonneg fun i _ =>
    Rat.cast_nonneg.mpr (P.unused_nonneg i))).trans H.net

include h hi in
theorem settle (H : A.Registered D) (U : D.Reserve) : ∃ Y u, P.Settled D U Y u := by
  let R (i : B) := Classical.choice (P.receipt h i)
  let Z s (i : B) : C.MarkBuy := fun b σ c =>
    DraftRow.record G F (X.entry i) b ((R i).bought s b σ c)
  let Y (s) := MarkBuy.pack (C := C) (Z s)
  let u (s) : C.MarkTally := fun b σ c => ∑ i, (R i).tally s b σ c
  have sub (i : B) s b σ c : Z s i b σ c ⊆ Y s b σ c :=
    subset_biUnion_of_mem (fun j => Z s j b σ c) (mem_univ i)
  have keep (i : B) s b σ c T e k (I : C.Incidence (X.entry i) T e k)
      (hn : ¬ K.secured b σ c T) (hm : ¬D.safe U (Y s) b σ c T) :
      Disjoint T ((R i).bought s b σ c) :=
    by_contra (fun hh => hm (DraftRow.record_safe h U (H.untouched i) (X.entry_single i)
      I hn hh (sub i s b σ c)))
  have pay (i : B) T (ht : T ∈ (A.row i).requests) s σ c
      (hs : P.gate i T true s) (hn : ¬K.secured true σ c T) :
      D.safe U (Y s) true σ c T := by
    obtain ⟨_,_,I⟩ := A.incidence h hi ht
    exact DraftRow.record_safe h U (H.untouched i) (X.entry_single i) I hn
      ((R i).pays T ht s σ c hs hn) (sub i s true σ c)
  refine ⟨Y,u,⟨?_,?_,?_⟩⟩
  · intro s
    have hv (i : B) : C.MarkBound (Z s i) ((R i).tally s) 21 3 :=
      DraftRow.record_bill (X.entry i) ((R i).bound s)
    exact (MarkBound.pack (N := fun _ => 3) hv).relax le_rfl (by simp [mul_comm])
  · have hm := sum_le_sum (s := univ) fun i _ => (R i).net
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm _ (86:ℝ)] at hm
    simp only [u,C.tally_sum,expect_sum_comm,Fee,Rat.cast_sum]
    exact hm
  intro i b σ c s T e k I hd hn
  by_cases hm : D.safe U (Y s) b σ c T
  · exact .inl hm
  right
  have hs := keep i s b σ c T e k I hn hm
  rcases (A.row i).protects b σ c T e k I hd hn (hs.mono_right ((R i).retained s b σ c)) with
    hh|⟨rfl,ht⟩
  · exact .inl (H.due hh)
  have hneg : ¬ P.gate i T true s := fun hh => hm (pay i T ht s σ c hh hn)
  refine .inr ⟨rfl,⟨ht,?_⟩,hneg⟩
  have L := (A.row i).duties T ht
  obtain ⟨W,hW,hw,hj⟩ := L.duty.partner
  obtain ⟨j,rfl⟩ := (X.mem _).mp hW
  obtain ⟨e,p,r,J,rfl,_⟩ := L.duty.contact h hi (X.entry_single i) hW hw hj
  refine ⟨j,?_,e,p,r,J,rfl⟩
  intro hj
  let z : B := ⟨j,hj⟩
  have hz : z ≠ i := fun hh => hw (congrArg (fun i : B => X.entry i) hh)
  by_cases hu : ({e,p,r} : Edges V) ∈ (A.row z).requests
  · have hg : P.gate z {e,p,r} true s :=
      of_not_not (fun hno => hneg ((P.complementary h hi ht hz hu).mpr hno))
    exact hm (pay z _ hu s σ c hg hn)
  have hy := (A.row z).paid_unquoted h.feasible J.flip hw.symm
    (b := true) (σ := σ) (c := c)
  have hw' := J.flip.incidence h.feasible
  rw [insert_comm p e] at hy hw'
  have hmiss := keep z s true σ c _ _ _ hw' hn hm
  exact hy hn (.inr hu) (hmiss.mono_right ((R z).retained s true σ c))

end Permissions
end DraftFamily
end
end Tuza.ColorPlan.RegularIndex
