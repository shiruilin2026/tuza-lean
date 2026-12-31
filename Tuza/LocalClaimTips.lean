import Tuza.LocalClaimPrice

/-! # Counting all vertex tests by the triangle multiplicities of the three edges -/
namespace Tuza.ColorPlan
open Finset Sym2 FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {S T : Edges V} {e : Sym2 V} {a b v : V}

def contactTips (G : SimpleGraph V) (e : Sym2 V) := univ.filter fun v =>
  ∃ a b, e = s(a,b) ∧ tri a b v ∈ triangles G

theorem contact_tips_mk :
    v ∈ contactTips G s(a,b) ↔ tri a b v ∈ triangles G := by
  constructor
  · intro hv
    obtain ⟨_,x,y,he,ht⟩ := mem_filter.mp hv
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ht
    rwa [tri_swap]
  exact fun ht => mem_filter.mpr ⟨mem_univ _,a,b,rfl,ht⟩

theorem contact_tips_card (G : SimpleGraph V) (e : Sym2 V) :
    (contactTips G e).card ≤ ((triangles G).filter (e ∈ ·)).card := by
  induction e using Sym2.ind with
  | h a b =>
    exact card_le_card_of_injOn (tri a b)
      (fun v hv => mem_filter.mpr ⟨contact_tips_mk.mp hv,by simp [tri]⟩)
      (fun v hv _ _ he => tri_tip_inj (contact_tips_mk.mp hv) he)

theorem contact_tips_all (hs : S ∈ triangles G) :
    contactVertices G S ⊆ S.biUnion (contactTips G) := by
  intro v hv
  obtain ⟨_,T,ht,⟨e,he,he'⟩,f,hf,hv⟩ := mem_filter.mp hv
  induction e using Sym2.ind with
  | h a b =>
    have form {U} (hu : U ∈ triangles G) (h : s(a,b) ∈ U) : ∃ z, U = tri a b z := by
      obtain ⟨x,y,z,_,_,_,rfl⟩ := (mem_triangles G).mp hu
      exact page_form h
    obtain ⟨x,rfl⟩ := form ht he'
    obtain ⟨y,rfl⟩ := form hs he
    have hh : v = a ∨ v = b ∨ v = x := by
      simp only [tri,mem_insert,mem_singleton] at hf
      rcases hf with rfl|rfl|rfl <;> simp at hv <;> grind
    apply mem_biUnion.mpr
    rcases hh with rfl|rfl|rfl
    · exact ⟨s(b,y),by simp [tri],contact_tips_mk.mpr (by rwa [tri_rotate v b y] at hs)⟩
    · exact ⟨s(y,a),by simp [tri],contact_tips_mk.mpr (by rwa [tri_rotate y a v])⟩
    exact ⟨s(a,b),he,contact_tips_mk.mpr ht⟩

theorem contact_vertices_bound (hs : S ∈ triangles G) :
    (contactVertices G S).card ≤ ∑ e ∈ S, ((triangles G).filter (e ∈ ·)).card :=
  (card_le_card (contact_tips_all hs)).trans
    (card_biUnion_le.trans (sum_le_sum fun e _ => contact_tips_card G e))

theorem contact_vertices_seven (hs : S ∈ triangles G)
    (hm : ∀ e ∈ S, ((triangles G).filter (e ∈ ·)).card ≤ 7) :
    (contactVertices G S).card ≤ 21 := by
  refine (contact_vertices_bound hs).trans ((sum_le_sum hm).trans ?_)
  rw [sum_const,triangles_triple G _ hs]
  decide

end
end Tuza.ColorPlan

