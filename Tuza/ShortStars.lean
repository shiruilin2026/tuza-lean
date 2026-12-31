import Tuza.ShortGrouping
import Tuza.ThirdLists
import Tuza.OverlapCap
import Tuza.UnsharedLists

/-! # Buying one edge for a group of short spokes (§15)

The grouped price holds even if the input family is indexed with
repetitions. The unused-color probability is then a lower bound. -/

namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Tickets Tuza.Requests
open Tuza.Credits (bit halfPow)
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)

variable {ι : Type*} {D : Finset ι} {E A L : ι → Sym2 V}

theorem red_star (hD : ∀ i ∈ D, {E i,A i,r} ∈ triangles G) (hn : D.Nonempty) :
    mass (fun c => ∃ i ∈ D, act (E i) (A i) c) ≤ 1/2 - halfPow (D.card + 1) := by
  induction r using Sym2.ind with | h u v =>
  obtain ⟨j,hj⟩ := hn
  have hvu := (show G.Adj u v from triangle_subset_edges G (hD j hj) (by simp : s(u,v) ∈ _)).ne.symm
  have : Nonempty V := ⟨u⟩
  choose! tip hu hv _ he using fun i hi => align_red (hD i hi)
  let U := D.image tip
  have hu' : u ∉ U := by
    rintro hm
    obtain ⟨i,hi,ht⟩ := mem_image.mp hm
    exact hu i hi ht
  have hf (y) (hy : y ∈ U) : Fixed y (spin u v true) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact spin_fixed (hu i hi) (hv i hi)
  let P := fun c => ∃ i ∈ D, act (E i) (A i) c
  have he₁ : (fun c => spin u v true c ∧ P c) = P := by
    ext c
    refine and_iff_right_of_imp ?_
    rintro ⟨i,hi,ht⟩
    rw [he i hi] at ht
    exact ht.1
  have he₂ : (fun c => spin u v true c ∧ ¬ P c) =
      fun c => spin u v true c ∧ ∀ y ∈ U, spin u y true c := by
    ext c
    refine and_congr_right fun hc => ?_
    constructor
    · rintro hh y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (neg_spin (b := u) (v := tip i) (t := false) c).mpr fun ht =>
        hh ⟨i,hi,by rw [he i hi]; exact ⟨hc,ht⟩⟩
    rintro hh ⟨i,hi,ht⟩
    rw [he i hi] at ht
    exact (neg_spin (t := false) c).mp (hh _ (mem_image_of_mem _ hi)) ht.2
  have hh := partition (spin u v true) P
  rw [he₁,he₂,spins u U (fun _ => true) hu' hf,spin_mean hvu] at hh
  change mass P ≤ _
  rw [Credits.halfPow_succ]
  linarith only [hh,Credits.halfPow_anti (show U.card ≤ D.card from card_image_le)]

/-- The two label functions are fixed before the cut and enabling. -/
structure ShortStars (C : ColorPlan G F) (D : Finset ι) (E A L : ι → Sym2 V) : Prop where
  valid : ∀ t ∈ D, ∃ S f j, C.ShortSpoke S f (E t) (A t) (L t) j

namespace ShortStars
variable (H : C.ShortStars D E A L) (M : ShortGrouping D L A)

def edge (x : Sym2 V ⊕ Sym2 V) : Sym2 V := x.elim id id

def active (x : Sym2 V ⊕ Sym2 V) (c : V → Bool) :=
  ∃ t ∈ M.group x, act (E t) (A t) c

def purchase (x : Sym2 V ⊕ Sym2 V) (c : V → Bool) :=
  if active (E := E) M x c then ({edge x} : Finset _) else ∅

omit [Fintype V] in
theorem hits {t} (ht : t ∈ D) {c} (hc : act (E t) (A t) c) :
    ¬ Disjoint ({E t,A t,L t} : Finset _) (purchase (E := E) M (M.label t) c) := by
  have hx : active (E := E) M (M.label t) c := ⟨t,mem_filter.mpr ⟨ht,rfl⟩,hc⟩
  refine not_disjoint_iff.mpr ⟨edge (M.label t),?_,by simp [purchase,hx]⟩
  rcases M.valid _ ht with ht|ht <;> simp [edge,ht]

include H
theorem cost (hf : IsFeasible (triangles G) F)
    (x : Sym2 V ⊕ Sym2 V) (hn : (M.group x).Nonempty) :
    (𝔼 c, ((purchase (E := E) M x c).card : ℚ)) ≤ 1/2 - halfPow ((M.group x).card + 1) := by
  have he : (𝔼 c, ((purchase (E := E) M x c).card : ℚ)) = mass (active (E := E) M x) := by
    apply expect_congr rfl
    intro c _
    by_cases hh : active (E := E) M x c <;> simp [purchase,hh,bit]
  rw [he]
  cases x with
  | inl x =>
    refine red_star (G := G) (r := x) ?_ hn
    intro t ht
    obtain ⟨_,_,_,B⟩ := H.valid t (mem_filter.mp ht).1
    rw [← M.same_red ht]
    exact B.triangle
  | inr x =>
    let U := (M.group (.inr x)).image E
    have hU : C.Tests x U := by
      intro e he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      obtain ⟨_,_,_,B⟩ := H.valid t (mem_filter.mp ht).1
      refine ⟨C.single_edge_blue hf B.single B.second,_,.inl B.outer,?_⟩
      rw [← M.same_spoke ht,insert_comm]
      exact B.triangle
    have hx : x ∈ G.edgeSet := by
      obtain ⟨t,ht⟩ := hn
      obtain ⟨_,_,_,B⟩ := H.valid t (mem_filter.mp ht).1
      rw [← M.same_spoke ht]
      exact triangle_subset_edges G B.triangle (by simp)
    refine le_trans ?_ ((longTake_bound hf hx hU).trans (sub_le_sub_left
      (Credits.halfPow_anti (Nat.succ_le_succ card_image_le)) _))
    apply mass_le
    rintro c ⟨t,ht,hc,hc'⟩
    exact ⟨_,mem_image_of_mem _ ht,M.same_spoke ht ▸ hc',hc⟩

/-- Even after paying 58 for all long crossings and 11/2 for every
possible marked short addition, a nonsingleton group fits its budget. -/
theorem group_bill (hf : IsFeasible (triangles G) F)
    (x : Sym2 V ⊕ Sym2 V) (hn : 2 ≤ (M.group x).card) :
    116 * (𝔼 c, ((purchase (E := E) M x c).card : ℚ)) +
      (58+11/2) * (M.group x).card ≤ 86 * (M.group x).card := by
  have hh := H.cost M hf x (card_pos.mp (by omega))
  by_cases hc : (M.group x).card = 2
  · rw [hc] at hh ⊢
    norm_num [halfPow] at hh ⊢
    linarith
  have h₃ : 3 ≤ ((M.group x).card : ℚ) := by exact_mod_cast (show 3 ≤ (M.group x).card by omega)
  linarith only [hh,h₃,Credits.halfPow_nonneg ((M.group x).card + 1)]

end ShortStars
end
end Tuza.ColorPlan
