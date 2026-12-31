import Tuza.ReserveView

/-! # Omitting a crossing demand with a single exterior option (§9) -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {i j : C.B}
    {e f r s : Sym2 V} {a b u v w t : V} {S : Finset V}
    (K : C.BlockKit) (h : IsFeasible (triangles G) F)

open Tuza.Credits (bit bit_le)

namespace BlockKit

/-- A crossing demand is unnecessary if every contact has its
noncrossing partner or a paid red edge. -/
def maySkip (K : C.BlockKit) (e : Sym2 V) (c : V → Bool) (σ : C.B → Fin 3) : Prop :=
  Cut.same c e = false ∧ ∀ f ∈ C.blue, ∀ r, C.Red r → {e,f,r} ∈ triangles G →
    Cut.same c f = true ∨ r ∈ K.buy false σ c

def protection (K : C.BlockKit) (a b u : V) (c : V → Bool) (σ : C.B → Fin 3) : Prop :=
  Cut.off a b u (fun x _ => x) c ∧
    ∀ r, C.MarkAt s(a,b) r → Cut.same c r = true → r ∈ K.buy false σ c

theorem protects {c : V → Bool} {σ : C.B → Fin 3}
    (hu : ∀ f ∈ C.blue, ∀ r ∉ extended G F, {s(a,b),f,r} ∈ triangles G → r = s(a,u))
    (hp : K.protection a b u c σ) : K.maySkip s(a,b) c σ := by
  refine ⟨hp.1.1,?_⟩
  intro f hf r hr ht
  obtain ⟨d,hd,hs⟩ := Cut.noncrossing ht c
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl
  · simp [hp.1.1] at hs
  · exact .inl hs
  rcases hr with he|hm
  · rw [hu f hf _ he ht] at hs
    exact False.elim (hp.1.2 (show c a = c u by simpa using hs).symm)
  exact .inr (hp.2 _ ⟨hm,f,hf,ht⟩ hs)

include h
theorem protected_mean (A : C.OneExterior a b u) (L : C.FewMarks s(a,b)) :
    1/12 ≤ 𝔼 c, 𝔼 σ, bit (K.protection a b u c σ) := by
  obtain ⟨t,S,D⟩ := A.view K h L
  obtain ⟨_,hbu,hua⟩ := tri_distinct A.triangle
  have hab : G.Adj a b := triangle_subset_edges G A.triangle (by simp [tri] : s(a,b) ∈ _)
  have ht : t ∉ S := D.center.elim (fun e => e.symm ▸ D.left) (fun e => e.symm ▸ D.right)
  apply Cut.few_marks hab hua.symm hbu (fun x _ => x) D.size D.left D.right D.tip ht
  by_cases hh : ∃ r, C.MarkAt s(a,b) r ∧ ¬
      ∀ c, Cut.few S t c → Cut.same c r = true → ∀ σ, r ∈ K.buy false σ c
  case neg =>
    left
    intro c hc σ
    exact ⟨hc.1,fun r hr h₁ => (by_contra fun n => hh ⟨r,hr,n⟩) c hc.2 h₁ σ⟩
  right
  obtain ⟨r,hr,hn⟩ := hh
  obtain ⟨hb,w,v,hw,va,vb,vu,hv,rfl⟩ := (D.classify _ hr).resolve_left hn
  have diff {y} (hy : y = a ∨ y = b) : v ≠ y := by grind only
  refine ⟨v,w,hv,va,vb,vu,diff D.center,diff hw,?_⟩
  intro c hc
  have aux (σ) (hp : Cut.same c s(w,v) = true → s(w,v) ∈ K.buy false σ c) :
      K.protection a b u c σ := by
    refine ⟨hc.1,?_⟩
    intro r h' he
    rcases D.classify _ h' with hpay|⟨hb',_⟩
    · exact hpay c hc.2 he σ
    obtain rfl := L.q _ _ hb' hb
    exact hp he
  constructor
  · intro hne σ
    exact aux σ (fun h => False.elim (hne (show c w = c v by simpa using h).symm))
  by_cases he : Cut.same c s(w,v) = true
  · obtain ⟨i,hi⟩ := hr.block
    have hg := C.zone_edge h (mem_filter.mp (C.sub i.property)).1 hi
    refine le_trans (K.third false i hi hg he) (expect_le_expect ?_)
    exact fun σ _ => bit_le fun h => aux σ fun _ => h
  refine le_expect univ_nonempty ?_
  intro σ _
  rw [Credits.bit_yes (aux σ (fun e => False.elim (he e)))]
  norm_num

/-- The tails saving of §9, with both the vertex bits and the actual
independent block choices averaged. -/
theorem tails_twelfth (A : C.OneExterior a b u) (L : C.FewMarks s(a,b))
    (hu : ∀ f ∈ C.blue, ∀ r ∉ extended G F, {s(a,b),f,r} ∈ triangles G → r = s(a,u)) :
    1/12 ≤ 𝔼 c, 𝔼 σ, bit (K.maySkip s(a,b) c σ) :=
  (K.protected_mean h A L).trans (expect_le_expect (fun _ _ =>
    expect_le_expect (fun _ _ => bit_le (K.protects hu))))

end BlockKit
end
end Tuza.ColorPlan
