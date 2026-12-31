import Tuza.Growth

/-! # The latent edge of a fan (§5)

Only the hypotheses needed to exclude a spoke and a loose edge are
recorded. A unique basic key with a single partner pins down the other
two edges of every such candidate triangle.
-/

namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {g k f r l : Sym2 V}
    {z x y u : V} (C : ColorPlan G F)

def LatentWitness (g k : Sym2 V) : Prop :=
  C.Eligible g ∧ (∀ c, C.BasicKey g c → c = k) ∧
    ∃ P : Finset (Sym2 V), {P} ∈ F ∧ ∃ w ∈ P, {g,w,k} ∈ triangles G

/-- Even for a reserve on a block input, a latent edge forces the
tagged edge to be the paired exterior edge and the partner to lie on
a single. -/
theorem latent_partner (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hl : C.LatentWitness g k) (ht : {g,f,r} ∈ triangles G)
    (hf : f ∈ occupied (F \ C.B) \ bases (F \ C.B)) (hr : C.Tag r l) :
    l = k ∧ r = k ∧ f ∈ core (F \ C.B) := by
  obtain ⟨hu,hkey,P,hP,w,hw,hpw⟩ := hl
  have hb := (C.eligible_basic h hinj hu (.inl ⟨f,hf,r,hr,ht⟩)).1
  have hlk := hkey l hb
  have hrk := (C.exterior_tag hr hb.1).trans hlk
  refine ⟨hlk,hrk,?_⟩
  rw [hrk] at ht
  rw [partner_of_same_red ht hpw]
  exact mem_biUnion.mpr ⟨_,C.single_ordinary hP,by simpa using hw⟩

/-- This is the exclusion needed for the latent-edge case of §5. -/
theorem latent_no_spoke (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (hl : C.LatentWitness g k) (ht : {g,f,r} ∈ triangles G)
    (hf : f ∈ occupied (F \ C.B) \ core (F \ C.B)) (hr : C.Tag r l) : False := by
  obtain ⟨ho,hn⟩ := mem_sdiff.mp hf
  have hb : f ∉ bases (F \ C.B) := by
    intro hm
    obtain ⟨i,hi,hfi⟩ := mem_biUnion.mp hm
    exact hn (mem_biUnion.mpr ⟨_,(mem_filter.mp hi).1,hfi⟩)
  exact hn (C.latent_partner h hinj hl ht (mem_sdiff.mpr ⟨ho,hb⟩) hr).2.2

/-- The short edge zx has the latent witness when the tip u is its
only basic tip and the partner edge xu belongs to a single. -/
theorem fan_latent_edge (h : IsOptimal (triangles G) F) (hs : {tri z x y} ∈ F)
    (hx : C.HasBasicTip z x u) (hy : C.HasBasicTip z y u)
    (hlong : Three (C.HasBasicTip x y)) (honly : ∀ v, C.HasBasicTip z x v → v = u)
    (hp : ∃ P : Finset (Sym2 V), {P} ∈ F ∧ s(x,u) ∈ P) :
    C.LatentWitness s(z,x) s(z,u) := by
  have he := (C.fan_eligible h hs hx hy hlong).1
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have heq := (ha.fan hb h hs).1
  refine ⟨he,?_,?_⟩
  · intro c hc
    obtain ⟨v,hv⟩ := hc.tip
    exact ((hv.eq_iff ha hs (by simp [tri])).mpr (honly v ⟨_,hv⟩)).trans heq
  · obtain ⟨P,hP,hxu⟩ := hp
    exact ⟨P,hP,_,hxu,by rw [← tri_edges]; exact ha.1⟩

/-- The same construction expressed directly with the single-partner
predicate for the short contact. -/
theorem fan_latent (h : IsOptimal (triangles G) F) (hs : {tri z x y} ∈ F)
    (hx : C.HasBasicTip z x u) (hy : C.HasBasicTip z y u)
    (hlong : Three (C.HasBasicTip x y)) (honly : ∀ v, C.HasBasicTip z x v → v = u)
    (hp : SinglePartner F (tri z x y) (tri z x u)) :
    C.LatentWitness s(z,x) s(z,u) := by
  obtain ⟨P,hP,hne,hdis⟩ := hp
  obtain ⟨w,hw,hwP⟩ := not_disjoint_iff.mp hdis
  have hn : s(z,u) ∉ extended G F := (C.fan_basic_keys h hs hx hy).1.1
  have hsep : Disjoint P (tri z x y) := by
    simpa only [Function.onFun,support_singleton] using
      h.feasible.disjoint hP hs (fun he => hne (singleton_injective he))
  refine C.fan_latent_edge h hs hx hy hlong honly ⟨P,hP,?_⟩
  rw [tri_edges,mem_insert,mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · exact False.elim (disjoint_left.mp hsep hwP (by simp [tri]))
  · exact hwP
  · exact False.elim (hn (mem_union_left _ (IsFeasible.single_sub hP hwP)))

end Tuza.ColorPlan
