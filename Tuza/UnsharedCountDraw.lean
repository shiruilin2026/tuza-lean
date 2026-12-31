import Tuza.UnsharedSplit

/-! # Separating unconditional duties from independent contact splits -/
namespace Tuza.ColorPlan.RegularIndex
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} (X : C.RegularIndex)
    {i j : Fin (singleCount F)} {e f r k g t : Sym2 V} {S T U W Z : Edges V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
open Tuza.Requests Tuza.Tickets
variable (K : C.BlockKit) (P : X.Plans) (D : Finset (Edges V)) (L : JointDraw V → GroupLaw V)

open Credits (halfPow bit)
variable (Q : X.Orders)
    {b : Bool} {w : JointDraw V} {s : Draw (ContactIndex V)} {p : Sym2 V}

def splitsLong (i : Fin (singleCount F)) (f : Sym2 V) :=
  (C.basicTriangles f).filter fun T => ¬ X.ToRegular i T ∧ ¬ X.Near D i T ∧
    ¬ C.Dispensable (X.entry i) T

def fixedLong (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V) (b : Bool) :=
  (C.fullTriangles f).filter fun T => T ∉ X.splitsLong D i f ∧
    ¬ C.Dispensable (X.entry i) T ∧
    (∃ p r, p ∈ C.blue ∧ C.Red r ∧ C.NeedsPayment b r ∧ T = {f,p,r}) ∧
    (∃ s, ¬X.longPermit D L Q i f w b s T)

theorem refusal_mem (hp : p ∈ X.refusals D L Q i f w b s) :
    ∃ r, C.Red r ∧ {f,p,r} ∈ triangles G ∧
      {f,p,r} ∈ X.fixedLong D L Q i f w b ∪ X.declined i b (X.splitsLong D i f) s := by
  obtain ⟨hp,r,hr,hn,ht,hd,hh⟩ := mem_filter.mp hp
  refine ⟨r,hr,ht,?_⟩
  by_cases hu : {f,p,r} ∈ X.splitsLong D i f
  · refine mem_union_right _ (mem_filter.mpr ⟨hu,?_⟩)
    obtain ⟨hB,hR,hN,_⟩ := mem_filter.mp hu
    exact fun hx => hh ⟨hB,fun z e u k H => False.elim (hR ⟨z,e,u,k,H⟩),
      fun _ => by rw [ite_eq_right hN]; exact hx⟩
  exact mem_union_left _ (mem_filter.mpr ⟨C.mem_fullTriangles.mpr ⟨ht,p,hp,r,hr,rfl⟩,
    hu,hd,⟨_,_,hp,hr,hn,rfl⟩,s,hh⟩)

include h
theorem refusals_count (i : Fin (singleCount F)) (f : Sym2 V) (w : JointDraw V)
    (b : Bool) (s : Draw (ContactIndex V)) :
    (X.refusals D L Q i f w b s).card ≤ (X.fixedLong D L Q i f w b).card +
      (X.declined i b (X.splitsLong D i f) s).card := by
  let E := X.refusals D L Q i f w b s
  have hj (p : E) := X.refusal_mem D L Q p.property
  choose r hr ht hh using hj
  let j (p : E) : Edges V := {f,p.val,r p}
  have hinj : Function.Injective j := by
    intro p q heq
    have hm : p.val ∈ ({f,q.val,r q} : Edges V) := by change p.val ∈ j q;rw [← heq];simp [j]
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with hu|hu|hu
    · have hc := triangles_triple G _ (ht p)
      rw [hu,insert_idem] at hc
      have hle := card_le_two (a := f) (b := r p)
      omega
    · exact Subtype.ext hu
    have hblue := (X.refusal_tests D L Q i f w b s _ p.property).blue
    exact False.elim (C.red_out h.feasible (hu.symm ▸ hr q) (mem_sdiff.mp hblue).1)
  have hsub : univ.image j ⊆ X.fixedLong D L Q i f w b ∪
      X.declined i b (X.splitsLong D i f) s := image_subset_iff.mpr (fun p _ => hh p)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe] at hc
  exact hc

theorem savings_bound (i : Fin (singleCount F)) (f : Sym2 V) (b : Bool) :
    (𝔼 w, halfPow (X.fixedLong D L Q i f w b).card) * (3/4)^(X.splitsLong D i f).card ≤
      X.savingLong D L Q i f b := by
  rw [← X.decline_factor i b (X.splitsLong D i f),expect_mul]
  refine expect_le_expect fun w _ => ?_
  rw [mul_expect]
  refine expect_le_expect fun s _ => ?_
  rw [← Credits.halfPow_add]
  exact Credits.halfPow_anti (X.refusals_count h D L Q i f w b s)

end
end Tuza.ColorPlan.RegularIndex
