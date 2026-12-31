import Tuza.Draft18Families
import Tuza.Draft19Full

/-! ## Simultaneous conditional short and D′ classes, §§15–19
The charges left outstanding are the long sides and the explicitly
identified unpaired requests. All released bases are purchased here. -/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type j} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs)
    {E : Finset (Edges V)} (f : E → Sym2 V) (cost : E → ℝ)
    (P : ∀ i : E, C.TicketSite i.val) (Y : E → C.MarkBuy) (y : E → C.MarkTally)
    (H : ∀ i : E, Tuza.ColorPlan.Short18.{v,max v j} C i.val (f i) (P i) (Y i) (y i) (cost i))

include hi H in
set_option maxHeartbeats 900000 in
theorem withShort18 (ho : ∀ i, B.single i ∉ E) :
    ∃ (R : B.Setup h P) (L : C.MarkBuy) (w : C.MarkTally),
      C.MarkBound L w 21 ((E.card : ℝ) + Fintype.card J + C.release.card + R.assembly.terms) ∧
      C.tallyWeight w + ((∑ j ∈ B.singlesLeft, R.tariff j : ℚ) : ℝ) ≤
        (∑ i, cost i) + 14 * C.release.card + 86 * Fintype.card J ∧
      ∀ b σ c (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (L b σ c) →
        (∀ (i : E) p q, C.Incidence i.val T p q → p = f i) ∧
        ∀ j p q, C.Incidence (B.single j) T p q → j ∈ B.singlesLeft ∧ T = B.request j := by
  obtain ⟨R⟩ := B.setup h P (Short18.nonprime f cost P Y y H) ho
  obtain ⟨hl,hp⟩ := Short18.pooled18 f cost P Y y H
  obtain ⟨Z,v,hZ,hv,hc⟩ := R.prepayments hi ho
  let X : C.MarkBuy := fun b σ c => MarkBuy.pack Y b σ c ∪ Z b σ c
  have hx : ∀ b σ c, MarkBuy.pack Y b σ c ⊆ X b σ c := fun _ _ _ => subset_union_left
  have hloc := R.local_guard (Y := X) (X := MarkBuy.pack Y) (fun σ c => hx true σ c)
    (fun i j _ => Short18.local18 f cost P Y y H (X := MarkBuy.pack Y)
      (fun _ _ _ => Subset.rfl) i j)
  obtain ⟨L,w,Hw⟩ := R.assembly.simultaneous18 h hi R.separate hloc (hl.union hZ)
  refine ⟨R,L,w,Hw.localCount,?_,?_⟩
  · have hw := Hw.cost
    rw [C.tally_add] at hw
    unfold RegularIndex.Draft22.input18 at hv
    linarith only [hp,hv,hw]
  intro b σ c K T hn hd
  have hm : ¬R.handled hi X b σ c T := fun ha => R.handled_after hi Hw hn ha hd
  constructor
  · intro i p q I
    by_contra he
    exact hm (Short18.duties18 f cost P Y y H R.A
      (fun i j => ⟨.inr ⟨i,j⟩,R.other i j⟩) hx (R.A.guard18 h hi) R.separate
      K b σ c i T p q I hn he).route
  intro j p q I
  exact (hc K b σ c j T p q I hn).resolve_left fun ha =>
    hm (R.handled_mono hi ha subset_union_right)
end
end Tuza.ColorPlan.Draft19.Batch
