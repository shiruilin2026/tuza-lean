import Tuza.UnsharedLong
import Tuza.RegularOneGeometry
import Tuza.PairedCases

/-! # The two spokes determining a regular neighbor (§15.2) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T W X Y R : Finset (Sym2 V)}
    {e f g d k l m n r s t a b p q d₁ d₂ f₁ f₂ : Sym2 V} {i j : PageGroup (Sym2 V)}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
variable {u v w x y z α β γ c δ : V}

/-- The neighbor has an ordinary choice surviving the supplement. -/
def CanUse (C : ColorPlan G F) (S : Finset (Sym2 V)) (f r l : Sym2 V)
    (T : Finset (Sym2 V)) : Prop :=
  ∃ g t m R, C.CommonContact S T f g t ∧ t ∉ extended G F ∧ t ≠ r ∧ t ≠ l ∧
    C.Regular T m R ∧ Disjoint R (supplement G F)

noncomputable def unsharedRegular (C : ColorPlan G F) (S : Finset (Sym2 V)) (f r l : Sym2 V) :=
  by
    classical
    exact (triangles G).filter (C.CanUse S f r l)

theorem mem_unsharedRegular (hf : IsFeasible (triangles G) F) :
    T ∈ C.unsharedRegular S f r l ↔ C.CanUse S f r l T := by
  classical
  refine ⟨fun hm => (mem_filter.mp hm).2, fun hm => mem_filter.mpr ⟨?_, hm⟩⟩
  obtain ⟨_, _, _, _, W, _⟩ := hm
  exact (hf.valid _ W.second).subset (mem_singleton_self _)

/-- Ordered spokes of one such choice, with its witnessing contact. -/
def ViaSpokes (C : ColorPlan G F) (S : Finset (Sym2 V)) (f r : Sym2 V)
    (T : Finset (Sym2 V)) (p q : Sym2 V) : Prop :=
  ∃ g t m R, C.CommonContact S T f g t ∧ t ∉ extended G F ∧ t ≠ r ∧
    C.Regular T m R ∧ p ∈ R.erase m ∧ q ∈ R.erase m ∧ p ≠ q ∧ q ∉ supplement G F

def ViaPage (C : ColorPlan G F) (S : Finset (Sym2 V)) (f r : Sym2 V)
    (T : Finset (Sym2 V)) (p : Sym2 V) (α β δ : V) :=
  C.ViaSpokes S f r T p s(α, δ) ∨ C.ViaSpokes S f r T p s(β, δ)

namespace ViaSpokes
variable (H : C.ViaSpokes S f r T p q)
include H

theorem single : {T} ∈ F := by
  obtain ⟨_, _, _, _, W, _⟩ := H
  exact W.second

theorem no_supp : q ∉ supplement G F := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hq⟩ := H
  exact hq

theorem meeting : ∃ v ∈ p, v ∈ q := by
  obtain ⟨_, _, _, _, _, _, _, L, hp, hq, _⟩ := H
  exact common_vertex_in_triangle L.triangle (mem_erase.mp hp).2 (mem_erase.mp hq).2

omit H in
theorem forces (A : C.ViaSpokes S f r T s(v, z) s(w, z)) : s(v, w) ∈ T := by
  obtain ⟨_, _, _, _, _, _, _, L, hp, hq, hn, _⟩ := A
  exact (L.other_edge hp hq hn) ▸ L.unused

theorem unique (hf : IsFeasible (triangles G) F) (B : C.ViaSpokes S f r X p q) : T = X := by
  obtain ⟨z, hp, hq⟩ := H.meeting
  obtain ⟨v, rfl⟩ := mk_from_mem hp
  obtain ⟨w, rfl⟩ := mk_from_mem hq
  rw [eq_swap (a := z) (b := v), eq_swap (a := z) (b := w)] at H B
  exact singleton_injective (hf.owner H.single B.single
    (by simpa using H.forces : s(v, w) ∈ _) (by simpa using B.forces))

end ViaSpokes

namespace ViaPage
variable (H : C.ViaPage S f r T p α β δ)
include H

theorem witness : ∃ q, (q = s(α, δ) ∨ q = s(β, δ)) ∧ C.ViaSpokes S f r T p q := by
  rcases H with H|H
  · exact ⟨_, .inl rfl, H⟩
  exact ⟨_, .inr rfl, H⟩

theorem single : {T} ∈ F := H.elim ViaSpokes.single ViaSpokes.single

theorem intersects : ∃ v ∈ p, v = α ∨ v = β ∨ v = δ := by
  obtain ⟨_, hq, W⟩ := H.witness
  obtain ⟨v, hv, h⟩ := W.meeting
  exact ⟨v, hv, by rcases hq with rfl|rfl <;> rw [Sym2.mem_iff] at h <;> grind only⟩

theorem repeated (hf : IsFeasible (triangles G) F) (B : C.ViaPage S f r X p α β δ)
    (hne : T ≠ X) : ∃ T₁ T₂, C.ViaSpokes S f r T₁ p s(α, δ) ∧ C.ViaSpokes S f r T₂ p s(β, δ) := by
  rcases H with H|H <;> rcases B with B|B
  · exact (hne (H.unique hf B)).elim
  · exact ⟨_, _, H, B⟩
  · exact ⟨_, _, B, H⟩
  exact (hne (H.unique hf B)).elim

end ViaPage

/-- The two spokes on the page, and their common base, are all
outside the first book. -/
structure SeparatePage (i : PageGroup (Sym2 V)) (α β δ : V) : Prop where
  ne : α ≠ β
  base : s(α, β) ∉ support i
  left : s(α, δ) ∉ support i
  right : s(β, δ) ∉ support i

namespace SeparatePage
variable (P : SeparatePage i α β δ)
include P

omit [Fintype V] in
theorem unique (hp : p ∈ support i) {v w : V} (hv : v ∈ p) (hw : w ∈ p)
    (ha : v = α ∨ v = β ∨ v = δ) (hb : w = α ∨ w = β ∨ w = δ) : v = w := by
  by_contra hn
  have he : p = s(v, w) := (Sym2.mem_and_mem_iff hn).mp ⟨hv, hw⟩
  subst p
  obtain ⟨_, h₁, h₂, h₃⟩ := P
  grind only [Sym2.eq_swap]

theorem repeat_tip (hp : p ∈ support i) (hf : IsFeasible (triangles G) F)
    (A : C.ViaPage S f r T p α β δ) (B : C.ViaPage S f r X p α β δ)
    (hne : T ≠ X) : δ ∈ p := by
  obtain ⟨_, _, L, R⟩ := A.repeated hf B hne
  obtain ⟨v, hv, ha⟩ := L.meeting
  obtain ⟨w, hw, hb⟩ := R.meeting
  rw [Sym2.mem_iff] at ha hb
  obtain rfl := P.unique hp hv hw (by grind only) (by grind only)
  have h := P.ne
  grind only

end SeparatePage
end Tuza.ColorPlan
