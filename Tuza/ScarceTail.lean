import Tuza.ScarceMark
import Tuza.ScarceShared

/-! # Side payments on tails -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Credits (bit halfPow)
open Tickets (mass)
variable {K : C.BlockKit} {c : V → Bool} {σ : C.B → Fin 3}

abbrev TailRule (C : ColorPlan G F) := (V → Bool) → (C.B → Fin 3) → Finset (Sym2 V)

def BlockKit.TailCost (K : C.BlockKit) (S : Finset (Sym2 V)) (E : Finset (Sym2 V)) (p : ℚ) : Prop :=
  ∃ P : C.TailRule, (∀ c σ T e k, e ∈ E → C.Incidence S T e k → ¬ K.secured false σ c T →
    ¬Disjoint T (P c σ)) ∧ 44 * (𝔼 c, 𝔼 σ, ((P c σ).card : ℚ)) ≤ p

theorem BlockKit.TailCost.weaken {p q : ℚ} {E : Finset (Sym2 V)}
    (D : K.TailCost S E p) (hp : p ≤ q) : K.TailCost S E q := by
  obtain ⟨P,hh,hc⟩ := D
  exact ⟨P,hh,hc.trans hp⟩

theorem BlockKit.TailCost.union {p q : ℚ} {E D : Finset (Sym2 V)}
    (H : K.TailCost S E p) (J : K.TailCost S D q) : K.TailCost S (E ∪ D) (p+q) := by
  obtain ⟨P,hp,hc⟩ := H
  obtain ⟨Q,hq,hd⟩ := J
  refine ⟨fun c σ => P c σ ∪ Q c σ,?_,?_⟩
  · intro c σ T e k he I hn H
    obtain ⟨ha,hb⟩ := disjoint_union_right.mp H
    exact (mem_union.mp he).elim (fun h => hp c σ T _ _ h I hn ha)
      (fun h => hq c σ T _ _ h I hn hb)
  have hu : (𝔼 c, 𝔼 σ, ((P c σ ∪ Q c σ).card : ℚ)) ≤
      (𝔼 c, 𝔼 σ, ((P c σ).card : ℚ)) + (𝔼 c, 𝔼 σ, ((Q c σ).card : ℚ)) := by
    rw [← expect_add_distrib]
    refine expect_le_expect fun c _ => ?_
    rw [← expect_add_distrib]
    exact expect_le_expect fun σ _ => by exact_mod_cast card_union_le _ _
  linarith only [hc,hd,hu]

def crossingPay (e : Sym2 V) (c : V → Bool) :=
  if Cut.same c e = false then ({e} : Finset _) else ∅

theorem crossing_mean (he : e ∈ G.edgeSet) :
    (𝔼 c, ((crossingPay e c).card : ℚ)) = 1/2 := by
  rw [← Cut.edge_half he false]
  exact expect_congr rfl fun c _ => by by_cases hh : Cut.same c e = false <;> simp [crossingPay,hh]

theorem tail_crossing (K : C.BlockKit) (S : Finset (Sym2 V)) (he : e ∈ G.edgeSet) :
    K.TailCost S {e} 22 := by
  refine ⟨fun c _ => crossingPay e c,?_,?_⟩
  · intro c σ T q k hq I hn
    obtain rfl := mem_singleton.mp hq
    exact not_disjoint_iff.mpr ⟨_,I.demand_mem,by simp [crossingPay,(I.unpaid hn).1]⟩
  simp only [Fintype.expect_const,crossing_mean he]
  norm_num

theorem tail_full (K : C.BlockKit) (S : Finset (Sym2 V)) (hv : IsFeasible (triangles G) F)
    (hg : ∀ k, ¬C.BasicKey g k) :
    K.TailCost S {g} (11/2 * ((C.fullTriangles g).card + (C.exteriorBases g).card : ℚ)) := by
  refine ⟨fun c σ => K.payFull g σ c,?_,K.full_cost hv g hg⟩
  intro c σ T e k he I hn
  obtain rfl := mem_singleton.mp he
  exact K.payFull_hits I σ c hn

theorem Incidence.unsecured_option (I : C.Incidence S T e k)
    (hv : IsFeasible (triangles G) F) (hn : ¬ K.secured false σ c T)
    (he : C.fullTriangles e = C.exteriorBases e) :
    k ∈ T ∧ k ∈ C.exteriorOptions e ∧ Cut.same c e = false ∧ Cut.same c k = true := by
  have hh := I.full
  rw [he] at hh
  obtain ⟨ht,r,hr,ho⟩ := mem_exteriorBases.mp hh
  obtain rfl := C.tag_exterior ho (I.key_of_red hv hr (.inl ho))
  obtain ⟨hc,q,hq,hred,hq'⟩ := I.unpaid hn
  have hi := I.key_of_red hv hq hred
  obtain rfl := C.exterior_tag hi ho
  obtain ⟨ht,b,d,s,hb,hs,rfl⟩ := C.mem_baseTriangles.mp ht
  have hx := I.key_of_red hv (by simp : s ∈ _) hs
  obtain rfl := C.exterior_tag hx ho
  exact ⟨hr,mem_exteriorOptions.mpr ⟨ho,b,d,_,hb,.inl ⟨ho,rfl⟩,hs,ht⟩,hc,hq'⟩

namespace Scarce
variable (D : C.Scarce S f g m)
include D h

theorem active : f ∈ G.edgeSet ∧ g ∈ G.edgeSet ∧ m ∈ G.edgeSet := by
  have H {x} (hx : x ∈ S) := triangle_subset_edges G ((h.feasible.valid _ D.single).subset (mem_singleton_self _)) hx
  exact ⟨H D.first,H D.second,H D.last⟩

theorem tail_shared (K : C.BlockKit) (hg : C.fullTriangles g = C.exteriorBases g)
    (hm : C.fullTriangles m = C.exteriorBases m) :
    K.TailCost S {g,m} (44 * ((1 - halfPow (C.exteriorOptions g).card) / 2 +
      (1 - halfPow (C.exteriorOptions m).card) / 2 -
      ∑ r ∈ C.exteriorOptions g ∩ C.exteriorOptions m,
        mass (sharedOnly g m (C.exteriorOptions g ∪ C.exteriorOptions m) r))) := by
  refine ⟨fun c _ => shareTail g m (C.exteriorOptions g) (C.exteriorOptions m) c,?_,?_⟩
  · intro c σ T e k he I hn
    rcases mem_insert.mp he with rfl|he
    · obtain ⟨ht,hk,hc,hr⟩ := I.unsecured_option h.feasible hn hg
      have hs := share_hit (mem_union_left (C.exteriorOptions m) hk) hr
        (m := m) (.inl ⟨rfl,hk⟩) hc
      exact hs.elim (fun hh => not_disjoint_iff.mpr ⟨_,I.demand_mem,hh⟩)
        (fun hh => not_disjoint_iff.mpr ⟨_,ht,hh⟩)
    obtain rfl := mem_singleton.mp he
    obtain ⟨ht,hk,hc,hr⟩ := I.unsecured_option h.feasible hn hm
    have hs := share_hit (mem_union_right (C.exteriorOptions g) hk) hr
      (g := g) (.inr ⟨rfl,hk⟩) hc
    exact hs.elim (fun hh => not_disjoint_iff.mpr ⟨_,I.demand_mem,hh⟩)
      (fun hh => not_disjoint_iff.mpr ⟨_,ht,hh⟩)
  simp only [Fintype.expect_const]
  have he := D.active h
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr
    (share_cost _ _ (C.options_outer g) (C.options_outer m) h.feasible he.2.1 he.2.2)) (by norm_num)

theorem tail_P (K : C.BlockKit) (hg : C.fullTriangles g = C.exteriorBases g)
    (hm : C.fullTriangles m = C.exteriorBases m) (hg' : C.exteriorOptions g = {k})
    (hm' : C.exteriorOptions m = {k}) : K.TailCost S {g,m} (33/2) := by
  have H := mem_exteriorOptions.mp (show k ∈ C.exteriorOptions g by simp [hg'])
  have J := mem_exteriorOptions.mp (show k ∈ C.exteriorOptions m by simp [hm'])
  apply (D.tail_shared h K hg hm).weaken
  rw [hg',hm',inter_self,union_idempotent,sum_singleton,D.one_mass h H J]
  norm_num [halfPow]

end Scarce

end
end Tuza.ColorPlan

