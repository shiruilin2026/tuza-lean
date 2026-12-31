import Tuza.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Basic integral covering and packing, including the bounds of §1. -/
namespace Tuza
variable {E : Type*} [DecidableEq E] {H P : Finset (Finset E)} {C : Finset E}

/-- Least size of a cover. An empty family has value zero. All uses of attainment
below require that the family has no empty members. -/
noncomputable def tau (H : Finset (Finset E)) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset E, IsCover H C ∧ C.card = k}

omit [DecidableEq E] in
theorem IsCover.tau_le (h : IsCover H C) : tau H ≤ C.card :=
  Nat.sInf_le (s := {k : ℕ | ∃ D, IsCover H D ∧ D.card = k}) ⟨C, h, rfl⟩

omit [DecidableEq E] in
theorem TripleSystem.ne (h : TripleSystem H) {T} (ht : T ∈ H) : T.Nonempty :=
  Finset.card_pos.mp (by rw [h T ht]; decide)

theorem TripleSystem.exists_cover (h : TripleSystem H) :
    ∃ C, IsCover H C ∧ C.card = tau H := by
  let D := H.biUnion id
  have hd : IsCover H D := by
    intro T hT
    obtain ⟨e, he⟩ := h.ne hT
    exact ⟨e, he, Finset.mem_biUnion.mpr ⟨T, hT, he⟩⟩
  exact Nat.sInf_mem (s := {k : ℕ | ∃ C, IsCover H C ∧ C.card = k})
    ⟨_, D, hd, rfl⟩

theorem IsPacking.card_le_cover (hp : IsPacking H P) (hc : IsCover H C) :
    P.card ≤ C.card := by
  classical
  have meet (x : P) : ∃ e : E, e ∈ x.val ∧ e ∈ C := hc _ (hp.1 x.property)
  let f (x : P) : C := ⟨(meet x).choose, (meet x).choose_spec.2⟩
  have inj : Function.Injective f := by
    intro x y hxy
    by_contra ne
    have hne : x.val ≠ y.val := fun h => ne (Subtype.ext h)
    have de := hp.2 x.property y.property hne
    have hx : (f x).val ∈ x.val := (meet x).choose_spec.1
    rw [hxy] at hx
    exact Finset.disjoint_left.mp de hx (meet y).choose_spec.1
  simpa using Fintype.card_le_of_injective f inj

theorem TripleSystem.nu_le_tau (h : TripleSystem H) : nu H ≤ tau H := by
  obtain ⟨Q, hQ, e⟩ := exists_packing H
  obtain ⟨D, hD, d⟩ := h.exists_cover
  exact e ▸ d ▸ hQ.card_le_cover hD

theorem IsPacking.insert {T : Finset E} (hp : IsPacking H P) (ht : T ∈ H)
    (hd : ∀ S ∈ P, Disjoint T S) : IsPacking H (insert T P) := by
  refine ⟨Finset.insert_subset ht hp.1, ?_⟩
  rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
  exact ⟨hp.2, fun S hs _ => hd S hs⟩

theorem IsPacking.covers_of_max (hp : IsPacking H P) (hm : P.card = nu H)
    (h3 : TripleSystem H) : IsCover H (P.biUnion id) := by
  intro T ht
  by_contra! hn
  have hd : ∀ S ∈ P, Disjoint T S := by
    intro S hs
    exact Finset.disjoint_left.mpr fun e he hx =>
      hn e he (Finset.mem_biUnion.mpr ⟨S, hs, hx⟩)
  have nt : T ∉ P := by
    intro h
    obtain ⟨e, he⟩ := h3.ne ht
    exact Finset.disjoint_left.mp (hd T h) he he
  have hi := (hp.insert ht hd).card_le
  rw [Finset.card_insert_of_notMem nt, hm] at hi
  omega

theorem IsPacking.card_union (hp : IsPacking H P) (h3 : TripleSystem H) :
    (P.biUnion id).card = 3 * P.card := by
  rw [Finset.card_biUnion (t := id) (s := P) hp.2]
  calc
    _ = ∑ _ ∈ P, (3 : ℕ) := Finset.sum_congr rfl fun T hT => h3 T (hp.1 hT)
    _ = _ := by simp [Nat.mul_comm]

theorem TripleSystem.tau_le_three_nu (h : TripleSystem H) : tau H ≤ 3 * nu H := by
  obtain ⟨Q, hQ, e⟩ := exists_packing H
  simpa [hQ.card_union h, e] using (hQ.covers_of_max e h).tau_le

end Tuza
