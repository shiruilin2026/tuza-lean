import Tuza.ListKeys

/-! # Lower bounds on basic and full list sizes -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} (C : ColorPlan G F) {S : Finset (Sym2 V)}
    {e f g a b c l k : Sym2 V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs) (hs : {S} ∈ F)
    (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)

/-- Two witnesses with different classes. -/
def Two {X : Type*} (p : X → Prop) := ∃ a b, p a ∧ p b ∧ a ≠ b

/-- Three witnesses with different classes. -/
def Three {X : Type*} (p : X → Prop) :=
  ∃ a b c, p a ∧ p b ∧ p c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem Two.avoid {X : Type*} {p : X → Prop} (h : Two p) (t : X) :
    ∃ a, p a ∧ a ≠ t := by
  obtain ⟨a,b,ha,hb,hab⟩ := h
  by_cases hh : a = t
  · exact ⟨b,hb,hh ▸ hab.symm⟩
  exact ⟨a,ha,hh⟩

theorem Three.avoid {X : Type*} {p : X → Prop} (h : Three p) (s t : X) :
    ∃ a, p a ∧ a ≠ s ∧ a ≠ t := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h
  by_contra! hn
  by_cases h₁ : a = s
  · exact hbc ((hn b hb (h₁ ▸ hab.symm)).trans (hn c hc (h₁ ▸ hac.symm)).symm)
  have ht := hn a ha h₁
  by_cases h₂ : b = s
  · exact hac (ht.trans (hn c hc (h₂ ▸ hbc.symm)).symm)
  exact hab (ht.trans (hn b hb h₂).symm)

include h hinj hs he hf hef in
/-- At most one of two bases in different classes on f can be paired
with the base at e. -/
theorem base_pair_limit (ha : C.BaseKey e a) (hb : C.BaseKey f b)
    (hc : C.BaseKey f c) (hbc : b ≠ c) : a = b ∨ a = c := by
  by_contra! hn
  obtain ⟨i,d,r,hi,hri,hr,ht⟩ := ha
  obtain ⟨j,u,s,hj,hsj,hz,hu⟩ := hb
  obtain ⟨m,v,t,hm,htm,hw,hv⟩ := hc
  have h₁ := C.two_base_contacts h hinj hs he hf hef ht hu rfl rfl
    hi hj hr hz hri hsj hn.1
  have h₂ := C.two_base_contacts h hinj hs he hf hef ht hv rfl rfl
    hi hm hr hw hri htm hn.2
  have hap := C.same_edge_inputs_of_tags h hinj hu hv rfl rfl hj hm hz hw hsj htm hbc
  have heq := Paired.unique h.feasible h₁ h₂
  subst v
  induction u using Sym2.ind with | h x y =>
    exact hap x (by simp) (by simp)

end Tuza.ColorPlan
