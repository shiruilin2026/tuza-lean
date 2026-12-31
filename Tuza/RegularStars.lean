import Tuza.RegularRates
import Tuza.RegularBits

/-! # Conditional inactivity tests on one demand

The local priority, request and book tests use blue partner edges.
At a fixed demand two distinct partners cannot use the same tip.
More generally, repeated tests may be merged without reducing the
probability bound.
-/
namespace Tuza.ColorPlan
open Finset Sym2
open Tuza.Credits (bit halfPow)
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z u v t : V} {e f r : Sym2 V} {A B : Finset (Sym2 V)}

structure Trial (C : ColorPlan G F) (e f : Sym2 V) : Prop where
  blue : f ∈ C.blue
  contact : ∃ r, C.Red r ∧ {e,f,r} ∈ triangles G

def Tests (C : ColorPlan G F) (e : Sym2 V) (A : Finset (Sym2 V)) : Prop :=
  ∀ f ∈ A, C.Trial e f

def Pass (e : Sym2 V) (A : Finset (Sym2 V)) (c : V → Bool) :=
  Cut.same c e = false ∧ ∀ f ∈ A, Cut.same c f = true

def side (x : V) (A : Finset (Sym2 V)) : Finset V := univ.filter fun v => s(x,v) ∈ A

@[simp] theorem mem_side : v ∈ side x A ↔ s(x,v) ∈ A := by simp [side]

namespace Trial
variable (D : C.Trial s(x,y) f)
include D

theorem form : ∃ t, t ≠ x ∧ t ≠ y ∧
    ((f = s(x,t) ∧ C.Red s(y,t)) ∨ (f = s(y,t) ∧ C.Red s(x,t))) := by
  obtain ⟨r,hr,ht⟩ := D.contact
  obtain ⟨a,b,t,hxy,rfl,rfl,hq⟩ := named_contact ht rfl
  have hd := tri_distinct (hq ▸ ht : tri a b t ∈ triangles G)
  rcases Sym2.eq_iff.mp hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,hd.2.2,hd.2.1.symm,.inl ⟨rfl,hr⟩⟩
  exact ⟨_,hd.2.1.symm,hd.2.2,.inr ⟨rfl,hr⟩⟩

theorem branch (he : f = s(x,v)) : v ≠ x ∧ v ≠ y ∧ C.Red s(y,v) := by
  obtain ⟨t,ht,ht',⟨rfl,hred⟩|⟨rfl,hred⟩⟩ := D.form
  · have htv : t = v := by rw [Sym2.eq_iff] at he; grind only
    subst t
    exact ⟨ht,ht',hred⟩
  have hne : x ≠ y := by
    obtain ⟨_,_,hq⟩ := D.contact
    exact (show G.Adj x y from triangle_subset_edges G hq (by simp : s(x,y) ∈ _)).ne
  rw [Sym2.eq_iff] at he
  grind only

theorem no_red (h : IsFeasible (triangles G) F) : ¬C.Red f :=
  fun hr => C.red_out h hr (mem_sdiff.mp D.blue).1

end Trial

namespace Tests
variable (D : C.Tests s(x,y) A)
include D

theorem flip : C.Tests s(y,x) A := by rw [eq_swap]; exact D

theorem branch (hv : v ∈ side x A) : v ≠ x ∧ v ≠ y ∧ C.Red s(y,v) :=
  (D _ (mem_side.mp hv)).branch rfl

theorem distinct (h : IsFeasible (triangles G) F) : Disjoint (side x A) (side y A) :=
  disjoint_left.mpr fun _ hv hv' => (D _ (mem_side.mp hv')).no_red h (D.branch hv).2.2

theorem count : (side x A).card + (side y A).card ≤ A.card := by
  let L := (side x A).image (fun v => s(x,v))
  let R := (side y A).image (fun v => s(y,v))
  have hsub : L ∪ R ⊆ A := by
    intro f hf
    rcases mem_union.mp hf with hf|hf <;> obtain ⟨_,hv,rfl⟩ := mem_image.mp hf <;>
      exact mem_side.mp hv
  have hd : Disjoint L R := by
    refine disjoint_left.mpr fun f hx hy => ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hy
    have hun := (D.branch hu).2.1
    have hne := (show G.Adj x y from by
      obtain ⟨_,_,ht⟩ := (D _ (mem_side.mp hu)).contact
      exact triangle_subset_edges G ht (by simp : s(x,y) ∈ _)).ne
    rw [Sym2.eq_iff] at he
    grind only
  have hinj (x : V) : Function.Injective (fun v => s(x,v)) := by
    intro u v h
    rw [Sym2.eq_iff] at h
    grind only
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd] at hc
  unfold L R at hc
  rwa [card_image_of_injective _ (hinj x),card_image_of_injective _ (hinj y)] at hc

theorem separate (h : IsFeasible (triangles G) F) (hn : x ≠ y) :
    Disjoint (insert x (side x A)) (insert y (side y A)) := by
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨fun hv => (mem_insert.mp hv).elim hn (fun hh => (D.flip.branch hh).2.1 rfl),
    fun hv => (D.branch hv).2.1 rfl,D.distinct h⟩

theorem pass (c : V → Bool) {b : Bool}
    (hl : ∀ v ∈ insert x (side x A), c v = b)
    (hr : ∀ v ∈ insert y (side y A), c v = !b) : Pass s(x,y) A c := by
  have hx := hl _ (mem_insert_self _ _)
  have hy := hr _ (mem_insert_self _ _)
  refine ⟨by simp [hx,hy],?_⟩
  intro f hf
  obtain ⟨t,_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩ := (D f hf).form
  · simp [hx,hl t (mem_insert_of_mem (mem_side.mpr hf))]
  simp [hy,hr t (mem_insert_of_mem (mem_side.mpr hf))]

theorem probability (h : IsFeasible (triangles G) F) (hn : x ≠ y) :
    halfPow (A.card + 1) ≤ 𝔼 c : V → Bool, bit (Pass s(x,y) A c) := by
  refine Credits.Colors.align_bound (insert_nonempty _ _) (D.separate h hn) ?_ ?_
  · have := D.count
    have := card_insert_le x (side x A)
    have := card_insert_le y (side y A)
    omega
  rintro c ⟨b,hl,hr⟩
  exact D.pass c hl hr

end Tests

theorem Tests.insert (D : C.Tests e A) (H : C.Trial e f) : C.Tests e (insert f A) := by
  intro g hg
  rcases mem_insert.mp hg with rfl|hg
  · exact H
  exact D g hg

theorem Tests.union (D : C.Tests e A) (H : C.Tests e B) : C.Tests e (A ∪ B) :=
  fun f hf => (mem_union.mp hf).elim (D f) (H f)

theorem Tests.chance (D : C.Tests e A) (h : IsFeasible (triangles G) F)
    (he : e ∈ G.edgeSet) : halfPow (A.card + 1) ≤ 𝔼 c : V → Bool, bit (Pass e A c) := by
  induction e using Sym2.ind with | h x y =>
  exact D.probability h (show G.Adj x y from he).ne

end
end Tuza.ColorPlan
