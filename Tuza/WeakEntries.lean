import Tuza.WeakDiscount
import Tuza.WeakBooks

/-! # A two-contact list and its activation price -/
namespace Tuza.ColorPlan
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {e f g k l m r : Sym2 V} {a x y z u v w : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)

open Tuza.Tickets Tuza.Requests
open Tuza.Credits (halfPow bit)
variable {p q d t : Sym2 V}

structure TwoEntries (C : ColorPlan G F) (e f p r k : Sym2 V) : Prop where
  first : {e,f,r} ∈ triangles G
  second : {e,p,k} ∈ triangles G
  blue : f ∈ C.blue
  other : p ∈ C.blue
  outer : r ∉ extended G F
  extra : k ∉ extended G F
  diff : r ≠ k
  list : C.basicTriangles e = {{e,f,r},{e,p,k}}

theorem two_entries (hs : {S} ∈ F) (he : e ∈ S) (hl : C.basicSize e = 2)
    (A : C.BasicKey e r) : ∃ f p k, C.TwoEntries e f p r k := by
  obtain ⟨k,hk,hne⟩ := (C.two_basic hs he hl.ge).avoid r
  obtain ⟨hr,f,hf,ht⟩ := A
  obtain ⟨hw,p,hp,hu⟩ := hk
  have hn : ({e,f,r} : Finset _) ≠ {e,p,k} := fun hh =>
    hne ((C.basic_triangle_iff hs he ht hu rfl rfl (mem_sdiff.mp hp).1 hr).mpr hh).symm
  refine ⟨f,p,k,ht,hu,C.nonbase_blue hf,C.nonbase_blue hp,hr,hw,hne.symm,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨C.mem_basicTriangles.mpr ⟨ht,f,hf,r,hr,rfl⟩,
      C.mem_basicTriangles.mpr ⟨hu,p,hp,k,hw,rfl⟩⟩
  rw [card_pair hn]
  exact hl.le

namespace TwoEntries
variable (A : C.TwoEntries e f p r k)
include A

theorem mass_bound (hf : IsFeasible (triangles G) F) :
    mass (fun c => act e f c ∨ act e p c) ≤ 3/8 := by
  have H : C.Tests e {f,p} := by
    intro u hu
    rw [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨A.blue,r,.inl A.outer,A.first⟩
    exact ⟨A.other,k,.inl A.extra,A.second⟩
  have he := triangle_subset_edges G A.first (by simp : e ∈ _)
  have hq := onDemand_mean H hf he
  have hsub : mass (fun c => act e f c ∨ act e p c) ≤
      (𝔼 c, ((onDemand e {f,p} c).card : ℚ)) := by
    apply expect_le_expect
    intro c _
    by_cases h₁ : act e f c ∨ act e p c
    · have hh : Cut.same c e = false ∧ (5 < ({f,p} : Finset _).card ∨ ¬ Pass e {f,p} c) := by
        rcases h₁ with h₁|h₁
        · exact ⟨h₁.1,.inr fun E => Bool.false_ne_true (h₁.2.symm.trans (E.2 _ (by simp)))⟩
        exact ⟨h₁.1,.inr fun E => Bool.false_ne_true (h₁.2.symm.trans (E.2 _ (by simp)))⟩
      simp [bit,h₁,onDemand,hh]
    simp [bit,h₁]
  refine hsub.trans (hq.trans ?_)
  have h₂ : ({f,p} : Finset _).card ≤ 2 := card_le_two
  generalize ({f,p} : Finset _).card = n at *
  interval_cases n <;> norm_num [rate,halfPow]

theorem activated {K : C.BlockKit} {b : Bool} {c : V → Bool} {σ : C.B → Fin 3}
    (he : e ∈ C.blue) (ht : T ∈ C.basicTriangles e) (hn : ¬K.secured b σ c T) :
    (T = {e,f,r} ∧ act e f c) ∨ (T = {e,p,k} ∧ act e p c) := by
  rw [A.list,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact .inl ⟨rfl,Bool.eq_false_iff.mpr fun h => hn ⟨e,by simp,.inl ⟨he,h⟩⟩,
      Bool.eq_false_iff.mpr fun h => hn ⟨f,by simp,.inl ⟨A.blue,h⟩⟩⟩
  exact .inr ⟨rfl,Bool.eq_false_iff.mpr fun h => hn ⟨e,by simp,.inl ⟨he,h⟩⟩,
    Bool.eq_false_iff.mpr fun h => hn ⟨p,by simp,.inl ⟨A.other,h⟩⟩⟩

end TwoEntries
end
end Tuza.ColorPlan
