import Tuza.ScarcePriority
import Tuza.MultiplePrice
import Tuza.PriorityLJoin

/-! # Regular neighbors of the priority classes -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {R : Finset (Sym2 V)}

def oppArea (C : ColorPlan G F) (d : Sym2 V) : Finset (Sym2 V) :=
  univ.filter fun x => C.OrdinarySpoke x ∧ x ∉ supplement G F ∧ Tuza.Opposed (F \ C.B) d x

theorem mem_oppArea : e ∈ C.oppArea d ↔
    C.OrdinarySpoke e ∧ e ∉ supplement G F ∧ Tuza.Opposed (F \ C.B) d e := by
  simp [oppArea]

theorem Calls.opp_spoke (A : C.Calls a d) (hf : IsFeasible (triangles G) F)
    (he : e ∈ C.oppArea d) : C.OrdinarySpoke d := by
  obtain ⟨⟨i,hi,hei,_⟩,_,j,hj,hdj,hej,_⟩ := mem_oppArea.mp he
  obtain rfl := (hf.mono sdiff_subset).owner hj (mem_filter.mp hi).1 hej hei
  exact ⟨_,hi,hdj,C.calls_free hf A⟩

theorem oppArea_sub (C : ColorPlan G F) (d : Sym2 V) :
    C.oppArea d ⊆ C.conflictSet d \ supplement G F := by
  intro e he
  obtain ⟨hs,hn,hh⟩ := mem_oppArea.mp he
  exact mem_sdiff.mpr ⟨mem_conflictSet.mpr (.inr ⟨hs.off_ordinary_core,hh⟩),hn⟩

theorem Calls.opp_count (A : C.Calls a d) (hf : IsFeasible (triangles G) F) :
    (C.oppArea d).card ≤ 2 := by
  rcases (C.oppArea d).eq_empty_or_nonempty with H|⟨x,hx⟩
  · simp [H]
  have hd := A.opp_spoke hf hx
  have hu := A.in_supplement hf hd
  have hh : C.oppArea d ⊆ (C.conflictSet d).erase d := by
    intro x hx
    obtain ⟨hh,hn⟩ := mem_sdiff.mp (C.oppArea_sub d hx)
    exact mem_erase.mpr ⟨(ne_of_mem_of_not_mem hu hn).symm,hh⟩
  have hc := card_le_card hh
  rw [card_erase_of_mem (mem_conflictSet.mpr (.inl rfl))] at hc
  have := hd.conflict_card hf
  omega

include h in
theorem CommonContact.in_area (H : C.CommonContact S T f g r) (hr : r ∉ extended G F)
    (L : C.Regular T m R) (hs : Disjoint R (supplement G F))
    (U : C.SideBase S f e a d k) (hk : k ∉ extended G F) (hn : r ≠ k) :
    ∃ x ∈ R.erase m, x ∈ C.oppArea d := by
  obtain ⟨x,hx,ho⟩ := H.base_opposite h hr L hs U.edge U.other U.call hk U.triangle hn
  exact ⟨x,hx,mem_oppArea.mpr ⟨L.spoke hx,disjoint_left.mp hs (mem_erase.mp hx).2,ho⟩⟩

namespace RegularIndex
variable (I : C.RegularIndex) (P : I.Plans)

/-- The red labels of links at a particular demand f. -/
def usesKey (S : Finset (Sym2 V)) (f : Sym2 V) (n : I.sites) (k : Sym2 V) :=
  ∃ g, C.CommonContact S (I.single n) f g k ∧ k ∉ extended G F

include h

theorem one_per_key (k : Sym2 V) :
    ((I.enabledBasic P S f).filter fun n => I.usesKey S f n k).card ≤ 1 := by
  refine card_le_one.mpr fun n hn m hm => ?_
  obtain ⟨g,W,ho⟩ := (mem_filter.mp hn).2
  obtain ⟨g',W',ho'⟩ := (mem_filter.mp hm).2
  exact I.single_inj ((W.join ho).same_neighbor h (W'.join ho')).1

theorem L_neighbors (A : C.PriorityL S f e k) :
    ∑ n ∈ I.enabledBasic P S f, P.p n ≤ 5 := by
  let N := I.enabledBasic P S f
  let p := fun n => I.usesKey S f n k
  obtain ⟨a,d,U⟩ := A.outer.side A.side A.diff
  have hh : (∑ n ∈ N.filter p, P.p n) ≤ 1 := by
    refine le_trans (sum_le_sum fun n _ => (P.p_bounds n).2) ?_
    simpa [N,p] using (show (((I.enabledBasic P S f).filter
      fun n => I.usesKey S f n k).card : ℝ) ≤ 1 by exact_mod_cast I.one_per_key h P k)
  have hc := P.weighted_capacity (C.oppArea d) (fun n => if n ∈ N.filter (¬ p ·) then 1 else 0)
  have H : (∑ n ∈ N.filter (¬ p ·), P.p n) ≤ 2 * ((C.oppArea d).card : ℝ) := by
    have hu : (∑ n, (if n ∈ N.filter (¬ p ·) then (1 : ℝ) else 0) * P.p n) =
        ∑ n ∈ N.filter (¬ p ·), P.p n := by
          simp only [ite_mul,one_mul,zero_mul,← sum_filter]
          congr 1
          ext n
          simp only [mem_filter,mem_univ,true_and]
    rw [← hu]
    apply hc
    intro q
    by_cases hb : I.owner q ∈ N.filter (¬ p ·)
    case neg => simp only [hb,↓reduceIte]; split_ifs <;> norm_num
    obtain ⟨hn,hp⟩ := mem_filter.mp hb
    obtain ⟨_,g,t,W,ho⟩ := (mem_filter.mp hn).2
    have hne : t ≠ k := by rintro rfl; exact hp ⟨g,W,ho⟩
    obtain ⟨x,hx,hd⟩ := W.in_area h ho (I.regular q) (I.survives q) U A.outer.1 hne
    rw [I.pair,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp only [hb,hd,↓reduceIte] <;> split_ifs <;> norm_num
  rw [← sum_filter_add_sum_filter_not N p]
  have ht : ((C.oppArea d).card : ℝ) ≤ 2 := by exact_mod_cast U.call.opp_count h.feasible
  linarith only [hh,H,ht]

include hi

theorem C_neighbors (A : C.Scarce S f g m) (hg : 3 ≤ (C.exteriorOptions g).card) :
    (I.enabledBasic P S f).card ≤ (C.exteriorOptions g).card ∧
    (4 ≤ (C.exteriorOptions g).card → I.enabledBasic P S f = ∅) := by
  let N := I.enabledBasic P S f
  have H (n) (hn : n ∈ N) : (C.exteriorOptions g).card ≤ 3 ∧
      ∃ t ∈ C.exteriorOptions g, I.usesKey S f n t := by
    obtain ⟨b,t,_,_,W,ht,L,hs⟩ := I.enabledBasic_choice P hn
    have hh := W.exterior_bound h hi ht L hs A.second A.fg.symm
    rw [← card_exteriorOptions A.single A.second] at hh
    exact ⟨hh.1,t,mem_exteriorOptions.mpr (hh.2 hg),b,W,ht⟩
  refine ⟨?_,fun hq => eq_empty_of_forall_notMem fun n hn => ?_⟩
  · let : Nonempty (Sym2 V) := ⟨f⟩
    choose! t ht hu using fun n hn => (H n hn).2
    apply card_le_card_of_injOn t (fun n hn => ht n hn)
    intro n hn m hm he
    exact card_le_one.mp (I.one_per_key h P (S := S) (f := f) (t n))
      n (mem_filter.mpr ⟨hn,hu n hn⟩) m (mem_filter.mpr ⟨hm,he.symm ▸ hu m hm⟩)
  have := (H n hn).1
  omega

end RegularIndex

end
end Tuza.ColorPlan

