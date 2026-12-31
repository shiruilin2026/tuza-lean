import Tuza.ScarceBlock

/-! # The two-choice tail rule at every single -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits (bit)
open Tickets (mass)
open FullCut
namespace BlockKit
variable (K : C.BlockKit)

def HomeCost (K : C.BlockKit) (S : Finset (Sym2 V)) (p : ℚ) : Prop :=
  ∃ P : C.TailRule, (∀ c σ T e k, C.Incidence S T e k → ¬ C.Dispensable S T →
    ¬ K.secured false σ c T → ¬Disjoint T (P c σ)) ∧
      44 * (𝔼 c, 𝔼 σ, ((P c σ).card : ℚ)) ≤ p

theorem TailCost.home {K : C.BlockKit} {p : ℚ} {E : Finset (Sym2 V)}
    (D : K.TailCost S E p) (he : S ⊆ E) : K.HomeCost S p := by
  obtain ⟨P,hp,hh⟩ := D
  exact ⟨P,fun c σ T e k I _ => hp c σ T e k (he I.2.2.1) I,hh⟩

theorem tail_empty (S : Finset (Sym2 V)) (hm : C.fullTriangles m = ∅) :
    K.TailCost S {m} 0 := by
  refine ⟨fun _ _ => ∅,?_,by simp⟩
  intro c σ T e k he I
  obtain rfl := mem_singleton.mp he
  exact False.elim (notMem_empty _ (hm ▸ I.full))

include h

theorem side_few (D : C.Scarce S f g m) (hg : (C.exteriorOptions g).card = 1)
    (L : C.FewMarks g) : K.TailCost S {g} (22 - 44/12) := by
  refine ⟨fun c σ => K.payFull g σ c,?_,?_⟩
  · intro c σ T e k he I hn
    obtain rfl := mem_singleton.mp he
    exact K.payFull_hits I σ c hn
  obtain ⟨a,b,u,rfl,A,hu⟩ := D.one_exterior h.feasible hg
  have H : 1/12 ≤ K.fullChance s(a,b) := by
    refine (K.tails_twelfth h.feasible A L hu).trans
      (expect_le_expect fun _ _ => expect_le_expect fun _ _ => Credits.bit_le ?_)
    intro H
    refine ⟨H.1,?_⟩
    intro T ht
    obtain ⟨ht,f,hf,r,hr,rfl⟩ := C.mem_fullTriangles.mp ht
    exact (H.2 f hf r hr ht).elim (fun h => ⟨_,by simp,.inl ⟨hf,h⟩⟩)
      (fun h => ⟨_,by simp,.inr h⟩)
  linarith only [H,K.payFull_mean (D.active h).2.1]

theorem right_tail (hs : {S} ∈ F) (k : Sym2 V) :
    ∃ P : Rule V, Paid P 1 ∧ ∀ T e, C.Incidence S T e k → C.retained S e k →
      ∀ c σ, ¬ K.secured false σ c T → ¬ Disjoint T (P c) := by
  cases hq : C.index C.B.equivFin.symm k with
  | none =>
    refine ⟨fun c => Cut.select G c {k} true,(paid_select G _ true).mono (by simp),?_⟩
    intro T e I _ c σ hn
    obtain ⟨_,r,hr,hred,hc⟩ := I.unpaid hn
    have hx := tag_index (B := C.B) rfl C.B.equivFin.symm (I.key_of_red h.feasible hr hred)
    simp only [hq] at hx
    exact not_disjoint_iff.mpr ⟨r,hr,paid_mem (triangle_subset_edges G I.1 hr)
      (mem_singleton.mpr hx) hc⟩
  | some j =>
    let z := C.B.equivFin.symm j
    let E := S.filter fun e => C.retained S e k
    obtain ⟨D,hd,hh⟩ := two h.feasible hs rfl C.B.equivFin.symm j hq
    have hE : E.card ≤ 2 := (card_le_card (show E ⊆ D from fun e he =>
      hh e (mem_filter.mp he).1 (mem_filter.mp he).2)).trans hd
    refine ⟨fun c => E.filter fun e => K.warn z e c,?_,?_⟩
    · have hm : (𝔼 c, ((E.filter fun e => K.warn z e c).card : ℚ)) =
          ∑ e ∈ E, mass (K.warn z e) := by
        simp only [mass,← expect_sum_comm]
        exact expect_congr rfl fun c _ => by simp [bit]
      have hu : (∑ e ∈ E, mass (K.warn z e)) ≤ ∑ _e ∈ E, (1/4 : ℚ) := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨T,I,_⟩ := (mem_filter.mp he).2
        exact K.warn_chance h.feasible z (triangle_subset_edges G I.1 I.demand_mem) I.2.2.2.1
      have hc : (E.card : ℚ) ≤ 2 := by exact_mod_cast hE
      rw [sum_const,nsmul_eq_mul] at hu
      unfold Paid
      rw [hm,Nat.cast_one]
      linarith only [hc,hu]
    intro T e I H c σ hn
    have hc := (I.unpaid hn).1
    refine not_disjoint_iff.mpr ⟨_,I.demand_mem,mem_filter.mpr ⟨mem_filter.mpr ⟨I.2.2.1,H⟩,?_⟩⟩
    obtain ⟨ht,_,_,_,a,ha,r,_,hr,rfl⟩ := I
    have hx := tag_index (B := C.B) rfl C.B.equivFin.symm hr
    simp only [hq] at hx
    have hz : r ∈ C.zone z.val := by rw [zone,ite_eq_left z.property]; exact hx
    exact K.warn_hit h.feasible ht ha hz hc hn

include hi

theorem ordinary_tail (hs : {S} ∈ F) : K.HomeCost S 44 := by
  have hc := triangles_triple G _ ((h.feasible.valid _ hs).subset (mem_singleton_self _))
  obtain ⟨L,R,h₁,_,_,hh⟩ := two_choices hc _ ((structural h hi).unmatched hs)
  choose P hp ht using K.right_tail h hs
  have hu := Paid.many R P (fun _ => 1) fun k _ => hp k
  have hb := ((paid_select G L false).union hu).mono (show L.card + ∑ _k ∈ R, 1 ≤ 2 by simpa)
  refine ⟨fun c _ => Cut.select G c L false ∪ R.biUnion fun k => P k c,?_,?_⟩
  · intro c σ T e k I hn hu
    have hr : C.retained S e k := ⟨_,I,hn⟩
    rcases hh e I.2.2.1 k hr with hl|hk
    · exact not_disjoint_iff.mpr ⟨_,I.demand_mem,mem_union_left _
        (paid_mem (triangle_subset_edges G I.1 I.demand_mem) hl (I.unpaid hu).1)⟩
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (ht k T e I hr c σ hu)
    exact not_disjoint_iff.mpr ⟨x,hx,mem_union_right _ (mem_biUnion.mpr ⟨k,hk,hx'⟩)⟩
  simp only [Fintype.expect_const]
  unfold Paid at hb
  norm_num at hb
  linarith only [hb]

end BlockKit

end
end Tuza.ColorPlan

