import Tuza.MultipleSaving

/-! # One shared red pays both long demands on the joint saving event (§16) -/

namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Finset (Sym2 V)} {i j : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y c z α β γ : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)


open Tuza.Credits (bit)
open scoped Classical BigOperators

theorem savings_inactive {c : V → Bool}
    (hc : ∀ a ∈ C.basicTips u x, (c a = c x ↔ s(x,a) ∈ extended G F))
    (ht : {s(u,x),p,r} ∈ triangles G)
    (hp : p ∈ occupied (F \ C.B) \ bases (F \ C.B)) (hr : r ∉ extended G F) :
    ¬Simultaneous c s(u,x) p := by
  intro ha
  obtain ⟨i,j,z,he,rfl,rfl,ht'⟩ := named_contact ht rfl
  have hred := Trial.red_same ht ha.1 ha.2
  have hz : z ∈ C.basicTips u x := by
    apply C.basic_tip_triangle.mpr
    have ht'' : {s(u,x),s(i,z),s(j,z)} = tri u x z := by
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ht'
      exact ht'.trans (tri_swap ..)
    rw [← ht'']
    exact C.mem_basicTriangles.mpr ⟨ht,_,hp,_,hr,rfl⟩
  have hx := hc z hz
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hr (hx.mp (by simp at hred; exact hred.symm))
  have h₀ := hx.mpr (mem_union_left _ (in_old_support (mem_sdiff.mp hp).1))
  have hh := ha.2
  simp [h₀] at hh

namespace MultipleLengths
variable (A : C.MultipleLengths u v x)
include h hinj A

theorem hits (hb : (C.baseTriangles s(u,x)).card = 2)
    (hx : 2 ≤ (C.exteriorBases s(v,x)).card) :
    ∃ y z, C.ExteriorOption s(u,x) s(x,y) ∧ C.ExteriorOption s(v,x) s(x,y) ∧
      C.ExteriorOption s(u,x) s(x,z) ∧ C.ExteriorOption s(v,x) s(x,z) ∧
      (1/64 : ℚ) ≤ 𝔼 c : V → Bool, bit
        (twoSavingsEvent (G := G) (F := F) (C.basicTips u x ∪ C.basicTips v x) u v x y z c) ∧
      ∀ c : V → Bool,
        twoSavingsEvent (G := G) (F := F) (C.basicTips u x ∪ C.basicTips v x) u v x y z c →
        ∀ e, e = s(u,x) ∨ e = s(v,x) → ∀ p ∈ C.blue, ∀ r ∉ extended G F,
          {e,p,r} ∈ triangles G → Simultaneous c e p →
            r = (if c x = c y then s(x,y) else s(x,z)) := by
  have D := A.double h hinj hx
  obtain ⟨y,z,hne,hy,hy',hz,hz',hc⟩ := A.savings h D
  have hO : C.exteriorOptions s(u,x) = {s(x,y),s(x,z)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_exteriorOptions.mpr hy)
      (singleton_subset_iff.mpr (mem_exteriorOptions.mpr hz))) ?_
    rw [card_pair hne,card_exteriorOptions A.single D.second]
    exact (A.counts h hinj).2.trans hb.le
  refine ⟨y,z,hy,hy',hz,hz',hc,?_⟩
  intro c hcc e he p hp r hr ht ha
  have hm : r ∈ C.exteriorOptions s(u,x) := by
    by_cases hbase : p ∈ Tuza.bases (F \ C.B)
    · obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hbase
      have hi' := C.released_base hi hp hpi
      obtain ⟨d,hd,_⟩ := C.input _ hi'
      have H : r ∈ C.exteriorOptions e := mem_exteriorOptions.mpr
        ⟨hr,p,d,r,⟨i,hi',hpi,hd⟩,.inl ⟨hr,rfl⟩,.inl hr,ht⟩
      rcases he with rfl|rfl
      · exact H
      exact A.shared_options h hinj H
    have hlo := mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,hbase⟩
    rcases he with rfl|rfl
    · exact False.elim (savings_inactive (fun a h => hcc.2.2.2 a (mem_union_left _ h))
        ht hlo hr ha)
    exact False.elim (savings_inactive (fun a h => hcc.2.2.2 a (mem_union_right _ h))
      ht hlo hr ha)
  have hs := Trial.red_same ht ha.1 ha.2
  rw [hO,mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · simp at hs
    simp [hs]
  simp at hs
  have hn : c x ≠ c y := fun h => hcc.2.2.1 (h.symm.trans hs)
  simp [hn]

end MultipleLengths
end Tuza.ColorPlan

namespace Tuza.Requests
open Credits (bit)
open scoped BigOperators

theorem portion39 {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {e f r : Sym2 V}
    (ht : {e,f,r} ∈ triangles G) :
    (𝔼 s : Draw I, bit ((Policy.portion 39).granted true (s i))) = 13/24 ∧
    116 * (𝔼 t, 𝔼 s : Draw I, 𝔼 c, bit ((Policy.portion 39).granted (heads t) (s i) ∧ act e f c)) =
      39/4 := by
  constructor
  · rw [Policy.head_mean]
    norm_num [Policy.portion]
  rw [Policy.grant_cost,← show Tickets.mass (act e f) = 𝔼 c, bit (act e f c) from rfl,
    activation ht]
  norm_num [Policy.weight,Policy.portion]

end Tuza.Requests
