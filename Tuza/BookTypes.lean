import Tuza.SoleBase

/-! # Classification of full book contacts by type (Lemma 8.1)

Type counts the two demands having a basic spoke contact, and does
not count a mark or a reserve. All conclusions concern actual triangles.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {x y z d u v t : V} {i j b : PageGroup (Sym2 V)}
    {T U : Finset (Sym2 V)}

def HasBasicSpoke (C : ColorPlan G F) (e : Sym2 V) : Prop :=
  ∃ T, C.BasicSpoke e T

noncomputable def spokeType (C : ColorPlan G F) (x y z : V) : ℕ := by
  classical
  exact (if C.HasBasicSpoke s(x, z) then 1 else 0) +
    (if C.HasBasicSpoke s(y, z) then 1 else 0)

def AtMostOneBook (C : ColorPlan G F) (x y z : V) : Prop :=
  ∀ T U, (C.BookContact s(x, z) T ∨ C.BookContact s(y, z) T) →
    (C.BookContact s(x, z) U ∨ C.BookContact s(y, z) U) → T = U

theorem AtMostOneBook.swap (A : C.AtMostOneBook x y z) : C.AtMostOneBook y x z :=
  fun T U hT hU => A T U hT.symm hU.symm

def MarkedRow (C : ColorPlan G F) (x z : V) (b : PageGroup (Sym2 V)) : Prop :=
  ∀ T, C.BookContact s(x, z) T → ∃ u, T = tri x z u ∧ C.SpokeAt x z u ∧
    s(z, u) ∈ C.marks ∧ s(z, u) ∈ C.zone b

namespace BookRows
variable (L : C.BookRows x y z d i j) (h : IsOptimal (triangles G) F)
include L h

theorem at_most_one_of_base (A : T ∈ C.baseTriangles s(x, z)) : C.AtMostOneBook x y z := by
  obtain ⟨he,hn,_⟩ := L.sole_base h A
  exact fun _ _ hu hv => (he _ (hu.resolve_right (hn _))).trans
    (he _ (hv.resolve_right (hn _))).symm

/-- A spoke on either demand excludes a base on either demand. -/
theorem only_spokes (A : C.SpokeAt x z u) :
    (∀ T, C.BookContact s(x, z) T → C.SpokeContact s(x, z) T) ∧
    (∀ T, C.BookContact s(y, z) T → C.SpokeContact s(y, z) T) :=
  ⟨fun _ hT => hT.resolve_left (fun hb => L.base_no_left h hb A),
    fun _ hT => hT.resolve_left (fun hb => L.swap.base_no_right h hb A)⟩

theorem left_of_multiple (hm : ¬ C.AtMostOneBook x y z) : ∃ u, C.SpokeAt x z u := by
  by_contra hn
  have aux (T) (hT : C.BookContact s(x, z) T ∨ C.BookContact s(y, z) T) :
      ∃ u, T = tri y z u ∧ C.SpokeAt y z u := by
    rcases hT with (hT|hT)|(hT|hT)
    · exact False.elim (hm (L.at_most_one_of_base h hT))
    · obtain ⟨u,_,A⟩ := (L.spoke_iff h).mp hT
      exact False.elim (hn ⟨u,A⟩)
    · exact False.elim (hm (L.swap.at_most_one_of_base h hT).swap)
    exact (L.swap.spoke_iff h).mp hT
  apply hm
  intro T U hT hU
  obtain ⟨u,rfl,A⟩ := aux T hT
  obtain ⟨v,rfl,B⟩ := aux U hU
  have heq : u = v := by_contra fun hne => hn ⟨_,L.swap.two_imply_right h A B hne⟩
  rw [heq]

/-- With a marked spoke on the right all book contacts on the left
are marked in the very same block. -/
theorem marked_row (B : C.SpokeAt y z v) (hb : b ∈ C.B)
    (hm : s(z, v) ∈ insert (C.extra b) (support b)) : C.MarkedRow x z b := by
  intro T ht
  obtain ⟨u,rfl,A⟩ := (L.spoke_iff h).mp ((L.swap.only_spokes h B).2 T ht)
  obtain ⟨k,hk⟩ := C.tag_of_red A.red
  have heq := A.opp B L.single L.choice hk (k := k) (l := C.extra b)
    (.inr ⟨b,hb,rfl,hm⟩) h
  have hext : s(z, u) ∈ extended G F := by
    by_contra he
    have htag := C.tag_exterior he hk
    exact he ((htag.trans heq).symm ▸ C.block_subset_extended hb (mem_insert_self _ _))
  have hmark := A.red.resolve_left (not_not.mpr hext)
  obtain ⟨c,hc,hu⟩ := C.inBlock _ hmark
  have hcb := C.injective hc hb ((C.tag_block h.feasible hc hu hk).symm.trans heq)
  subst c
  exact ⟨u,rfl,A,hmark,by rwa [zone,ite_eq_left hb]⟩

/-- Type 0. If there is more than one contact, every red is a mark
through z in a common block. -/
theorem type_zero (h₀ : C.spokeType x y z = 0) :
    C.AtMostOneBook x y z ∨ ∃ b ∈ C.B, OnGroup b z ∧
      C.MarkedRow x z b ∧ C.MarkedRow y z b := by
  classical
  by_cases hm : C.AtMostOneBook x y z
  · exact .inl hm
  obtain ⟨u,A⟩ := L.left_of_multiple h hm
  obtain ⟨v,B⟩ := L.swap.left_of_multiple h (fun hm' => hm hm'.swap)
  have hx : ¬ C.HasBasicSpoke s(x, z) := by
    intro hx
    simp only [spokeType,ite_eq_left hx] at h₀
    omega
  have hmu := A.red.resolve_left (fun he => hx ⟨_,A.basic he⟩)
  obtain ⟨b,hb,hu⟩ := C.inBlock _ hmu
  have hy := L.swap.marked_row h A hb hu
  obtain ⟨v',heq,_,_,hv'⟩ := hy _ (.inr B.contact)
  obtain rfl := tri_tip_inj B.triangle heq
  rw [zone,ite_eq_left hb] at hv'
  exact .inr ⟨b,hb,block_endpoint (C.closes _ hb).1 hu (by simp),
    L.marked_row h B hb hv',hy⟩

theorem exterior_opposite (A : C.SpokeAt x z u) (he : s(z, u) ∉ extended G F)
    (B : C.SpokeAt y z v) : v = u := by
  obtain ⟨k,hk⟩ := C.tag_of_red B.red
  have heq := A.opp B L.single L.choice (k := s(z, u)) (.inl ⟨he,rfl⟩) hk h
  have hr := C.exterior_tag (heq.symm ▸ hk) he
  rw [Sym2.eq_iff] at hr
  grind only

/-- One basic spoke on the left determines every contact on that row. -/
theorem basic_row (A : C.SpokeAt x z u) (he : s(z, u) ∉ extended G F) :
    ∀ T, C.BookContact s(x, z) T ↔ T = tri x z u := by
  intro T
  constructor
  · intro hT
    obtain ⟨v,rfl,B⟩ := (L.spoke_iff h).mp ((L.only_spokes h A).1 T hT)
    by_cases hne : u = v
    · rw [hne]
    have D := L.two_imply_right h A B hne
    obtain rfl := L.exterior_opposite h A he D
    exact False.elim (hne (L.swap.exterior_opposite h D he B).symm)
  rintro rfl
  exact .inr A.contact

/-- The one-sided type 1 conclusion, including uniqueness of the choice tip. -/
theorem type_one_left (ha : C.HasBasicSpoke s(x, z)) (hb : ¬ C.HasBasicSpoke s(y, z)) :
    (∃ u, C.BasicSpoke s(x, z) (tri x z u) ∧
      (∀ T, C.BookContact s(x, z) T ↔ T = tri x z u) ∧
      (∀ T, ¬ C.BookContact s(y, z) T)) ∧
    (∀ v p q, C.OrdinaryChoice x y v p q → v = d) := by
  obtain ⟨T,hT⟩ := ha
  obtain ⟨u,rfl,A,he⟩ := (L.basic_iff h).mp hT
  have hn : ∀ v, ¬ C.SpokeAt y z v := by
    intro v B
    obtain rfl := L.exterior_opposite h A he B
    exact hb ⟨_,B.basic he⟩
  refine ⟨⟨u,hT,L.basic_row h A he,?_⟩,fun _ _ _ R => L.unique_choice h A (hn _) R⟩
  intro U hU
  obtain ⟨v,_,B⟩ := (L.swap.spoke_iff h).mp ((L.only_spokes h A).2 U hU)
  exact hn v B

/-- Type 1. The sole book contact is the basic spoke, and the ordinary
choice is unique. -/
theorem type_one (h₁ : C.spokeType x y z = 1) :
    C.AtMostOneBook x y z ∧
    (∃ T, C.BasicSpoke s(x, z) T ∨ C.BasicSpoke s(y, z) T) ∧
    (∀ v p q, C.OrdinaryChoice x y v p q → tri x y v = tri x y d) := by
  classical
  by_cases ha : C.HasBasicSpoke s(x, z)
  · have hb : ¬ C.HasBasicSpoke s(y, z) := by
      intro hb
      simp [spokeType,ha,hb] at h₁
    obtain ⟨⟨u,hu,he,hn⟩,hr⟩ := L.type_one_left h ha hb
    refine ⟨?_,⟨_,.inl hu⟩,fun v p q R => by rw [hr v p q R]⟩
    exact fun T U hT hU => ((he T).mp (hT.resolve_right (hn _))).trans
      ((he U).mp (hU.resolve_right (hn _))).symm
  have hb : C.HasBasicSpoke s(y, z) := by
    by_contra hb
    simp [spokeType,ha,hb] at h₁
  obtain ⟨⟨u,hu,he,hn⟩,hr⟩ := L.swap.type_one_left h hb ha
  refine ⟨?_,⟨_,.inr hu⟩,fun v p q R => by rw [hr v q p R.swap]⟩
  exact fun T U hT hU => ((he T).mp (hT.resolve_left (hn _))).trans
    ((he U).mp (hU.resolve_left (hn _))).symm

/-- Type 2. Both rows consist exactly of their common-tip basic spokes. -/
theorem type_two (h₂ : C.spokeType x y z = 2) :
    ∃ u, s(z, u) ∉ extended G F ∧ C.SpokeAt x z u ∧ C.SpokeAt y z u ∧
      (∀ T, C.BookContact s(x, z) T ↔ T = tri x z u) ∧
      (∀ T, C.BookContact s(y, z) T ↔ T = tri y z u) := by
  classical
  have hh : C.HasBasicSpoke s(x, z) ∧ C.HasBasicSpoke s(y, z) := by
    unfold spokeType at h₂
    split at h₂ <;> split at h₂ <;> simp_all only [and_self] <;> omega
  obtain ⟨⟨T,ht⟩,⟨U,hu⟩⟩ := hh
  obtain ⟨u,_,A,he⟩ := (L.basic_iff h).mp ht
  obtain ⟨v,_,B,hf⟩ := (L.swap.basic_iff h).mp hu
  obtain rfl := L.exterior_opposite h A he B
  exact ⟨_,he,A,B,L.basic_row h A he,L.swap.basic_row h B hf⟩

end BookRows
end Tuza.ColorPlan
