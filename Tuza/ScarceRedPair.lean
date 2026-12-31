import Tuza.ScarceTargets

/-! # Three independent triangles with two possibly marked reds -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W U : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {f g m a b d e k l p q r s t u v : Sym2 V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

variable {H D : GroupFamily (Sym2 V)} {P : Finset (Finset (Sym2 V))}

structure RedPair (C : ColorPlan G F) (D : GroupFamily (Sym2 V))
    (P : Finset (Finset (Sym2 V))) (a b r s t : Sym2 V) : Prop where
  single : DeletedSingles D (F \ C.B)
  packing : IsPacking (triangles G) P
  gain : score D + 3 ≤ 3 * P.card
  red : C.Red r
  red' : C.Red s
  outer : t ∉ extended G F
  bound : ∀ x ∈ P.biUnion id, x ∈ occupied D ∨ x = a ∨ x = b ∨ x = r ∨ x = s ∨ x = t

namespace PriorityJoin
variable (J : C.PriorityJoin S T f g t)
include J h

theorem red_pair (A : C.SideContact S f e a r) (B : C.SideContact T g k b s)
    (hrt : r ≠ t) (hst : s ≠ t) (hrs : r ≠ s) (hab : a ≠ b) :
    C.RedPair {{S},{T}} {{f,g,t},{e,a,r},{k,b,s}} a b r s t := by
  have hf := h.feasible
  have hS := C.single_ordinary J.left
  have hT := C.single_ordinary J.right
  have hfo := IsFeasible.single_sub hS J.first
  have hgo := IsFeasible.single_sub hT J.second
  have heo := IsFeasible.single_sub hS A.edge
  have hko := IsFeasible.single_sub hT B.edge
  have hto := C.red_out hf (r := t) (.inl J.outer)
  have hro := C.red_out hf A.red
  have hso := C.red_out hf B.red
  have diff {x y} (hx : x ∈ S) (hy : y ∈ T) : x ≠ y :=
    fun hh => disjoint_left.mp (J.separate hf) hx (hh.symm ▸ hy)
  have clear {l m k a b r : Sym2 V}
      (hl : l ∈ occupied (F \ C.B)) (hm : m ∈ occupied (F \ C.B)) (hk : k ∉ occupied (F \ C.B))
      (ha : a ∈ occupied (F \ C.B)) (hb : b ∈ occupied (F \ C.B)) (hr : r ∉ occupied (F \ C.B))
      (hla : l ≠ a) (hlb : l ≠ b) (hma : m ≠ a) (hmb : m ≠ b) (hkr : k ≠ r) :
      Disjoint ({l,m,k} : Finset _) {a,b,r} := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
    grind only
  have d₁ := clear hfo hgo hto heo A.occupied hro A.other.symm (A.miss hf J.left J.first)
    (diff A.edge J.second).symm (A.miss hf J.right J.second) hrt.symm
  have d₂ := clear hfo hgo hto hko B.occupied hso (diff J.first B.edge)
    (B.miss hf J.left J.first) B.other.symm (B.miss hf J.right J.second) hst.symm
  have d₃ := clear heo A.occupied hro hko B.occupied hso (diff A.edge B.edge)
    (B.miss hf J.left A.edge) (A.miss hf J.right B.edge).symm hab hrs
  refine ⟨⟨insert_subset hS (singleton_subset_iff.mpr hT),by simp⟩,?_,?_,A.red,B.red,J.outer,?_⟩
  · refine IsPacking.insert ?_ J.contact (by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact d₁
      · exact d₂)
    refine IsPacking.insert ?_ A.triangle (by
      intro u hu
      rw [mem_singleton.mp hu]
      exact d₃)
    exact (empty_packing _).insert B.triangle (by simp)
  · have neq {S U : Finset (Sym2 V)} (hs : S ∈ triangles G) (hd : Disjoint S U) :
        S ≠ U := by
      obtain ⟨p,hp⟩ := (triangles_triple G).ne hs
      exact fun hh => disjoint_left.mp hd hp (hh ▸ hp)
    have hne : {S} ≠ ({T} : PageGroup _) := fun hh =>
      diff J.first (singleton_injective hh ▸ J.first) rfl
    simp [score,books,hne,neq J.contact d₁,neq J.contact d₂,neq A.triangle d₃]
  · intro z hz
    simp only [biUnion_insert,singleton_biUnion,id_eq,occupied,mem_insert,mem_singleton,
      mem_union,support_singleton] at hz ⊢
    have := J.first
    have := J.second
    have := A.edge
    have := B.edge
    grind only

end PriorityJoin


namespace RedPair
variable (L : C.RedPair D P a b r s t)
include L h

theorem misses (A : C.Calls a d) (B : C.Calls b e) : d ∉ P.biUnion id ∧ e ∉ P.biUnion id := by
  have aux {x} (hx : x ∉ core (F \ C.B)) (ho : x ∈ extended G F)
      (hn : ¬C.Red x) : x ∉ P.biUnion id := by
    intro hh
    rcases L.bound x hh with h|h|h|h|h|h
    · exact hx (L.single.core_mem h)
    · exact hx (h.symm ▸ A.base_core)
    · exact hx (h.symm ▸ B.base_core)
    · exact hn (h.symm ▸ L.red)
    · exact hn (h.symm ▸ L.red')
    · exact L.outer (h ▸ ho)
  exact ⟨aux (C.calls_free h.feasible A) A.extended_mem A.cannot_be_red,
    aux (C.calls_free h.feasible B) B.extended_mem B.cannot_be_red⟩

theorem open_two (hs : C.Separate r s) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      r ∉ occupied H ∧ s ∉ occupied H ∧ t ∉ occupied H := by
  have hh (i) (hi : i ∈ C.B) : (({r,s} : Finset _) ∩ C.zone i).card ≤ 1 := by
    have ht := hs i hi
    apply card_le_one.mpr
    simp only [mem_inter,mem_insert,mem_singleton]
    grind only
  obtain ⟨H,ho,hsub,hback,hout⟩ := C.expose_sparse h hh
  exact ⟨H,ho,hsub,hout r (by simp) (C.red_out h.feasible L.red),
    hout s (by simp) (C.red_out h.feasible L.red'),fun hm => L.outer (hback hm)⟩

theorem open_shared (hn : ¬Apart r s) :
    ∃ H, IsOptimal (triangles G) H ∧ F \ C.B ⊆ H ∧
      r ∉ occupied H ∧ s ∉ core H ∧ t ∉ occupied H := by
  let R := ({r,t} : Finset (Sym2 V))
  let X := ({s} : Finset (Sym2 V))
  have hl (i) (hi : i ∈ C.B) :
      (R ∩ C.zone i).card ≤ 1 ∧ ((R ∪ X) ∩ C.zone i).card ≤ 2 ∧
        ∀ q ∈ (R ∪ X) ∩ C.zone i, ∀ q' ∈ (R ∪ X) ∩ C.zone i, q ≠ q' → ¬Apart q q' := by
    have ht : t ∉ C.zone i := by
      rw [zone,ite_eq_left hi]
      exact fun h => L.outer (C.block_subset_extended hi h)
    have hs : (R ∪ X) ∩ C.zone i ⊆ {r,s} := by
      intro x hx
      simp only [R,X,mem_inter,mem_union,mem_insert,mem_singleton] at hx ⊢
      grind only
    refine ⟨card_le_one.mpr ?_,(card_le_card hs).trans card_le_two,?_⟩
    · simp only [R,mem_inter,mem_insert,mem_singleton]
      grind only
    intro q hq q' hq' he
    have H := hs hq
    have H' := hs hq'
    simp only [mem_insert,mem_singleton] at H H'
    rcases H with rfl|rfl <;> rcases H' with rfl|rfl
    · contradiction
    · exact hn
    · exact fun h => hn h.symm
    contradiction
  obtain ⟨H,ho,hsub,hout,hcore,_⟩ := C.incident_requests h hl (by
    simp [R,C.red_out h.feasible L.red,C.red_out h.feasible (show C.Red t from .inl L.outer)])
    (by simpa [X] using (show s ∉ core (F \ C.B) from fun h' =>
      C.red_out h.feasible L.red' (core_subset _ h')))
  exact ⟨H,ho,hsub,hout _ (by simp [R]),hcore _ (by simp [X]),hout _ (by simp [R])⟩

end RedPair


end
end Tuza.ColorPlan

