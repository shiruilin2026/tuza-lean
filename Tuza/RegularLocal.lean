import Tuza.RegularHead

/-! # Locality of the regular heads corrections (§23)

At most fourteen partner tests are needed, plus one book tip and
the demand endpoints. Every other crossing is paid unconditionally.
-/
namespace Tuza.ColorPlan
open Finset Sym2 Signs
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {e : Sym2 V}
    {A : Finset (Sym2 V)}

theorem tests_local_bits (D : C.Tests e A) :
    ∃ W : Finset V, W.card ≤ A.card + 2 ∧ ∀ c d : V → Bool,
      (∀ v ∈ W, c v = d v) → Cut.same c e = Cut.same d e ∧ (Pass e A c ↔ Pass e A d) := by
  induction e using Sym2.ind with | h x y =>
  let W := insert x (insert y (side x A ∪ side y A))
  refine ⟨W,?_,?_⟩
  · have h₁ := card_insert_le x (insert y (side x A ∪ side y A))
    have h₂ := card_insert_le y (side x A ∪ side y A)
    have h₃ := (card_union_le _ _).trans D.count
    unfold W
    omega
  intro c d h
  have hx := h x (by simp [W])
  have hy := h y (by simp [W])
  have hs : Cut.same c s(x,y) = Cut.same d s(x,y) := by simp [hx,hy]
  have hg (f) (hf : f ∈ A) : Cut.same c f = Cut.same d f := by
    obtain ⟨u,_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩ := (D _ hf).form
    · simp [hx,h u (by simp [W,hf])]
    simp [hy,h u (by simp [W,hf])]
  refine ⟨hs,?_⟩
  unfold Pass
  rw [hs]
  exact and_congr_right fun _ => forall_congr' fun f => forall_congr' fun hf => by rw [hg f hf]

namespace RegularIndex
variable (X : C.RegularIndex) (K : C.BlockKit) (Q : X.Orders)
    (w : X.sites → Bool) (π : Equiv.Perm (Sym2 V)) (σ : C.B → Fin 3)
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
include h hi

theorem payment_local {s : X.sites} (he : e ∈ X.demands s) :
    ∃ W : Finset V, W.card ≤ 17 ∧ ∀ c d : V → Bool, (∀ v ∈ W, c v = d v) →
      X.payment K s e w (Q w s e) true π c σ = X.payment K s e w (Q w s e) true π d σ := by
  by_cases ht : X.tries s e w (Q w s e)
  case neg =>
    obtain ⟨W,hw,hh⟩ := tests_local_bits (C := C) (e := e) (A := ∅) (by simp [Tests])
    refine ⟨W,hw.trans (by simp),fun c d hn => ?_⟩
    simp [payment,ht,(hh c d hn).1]
  obtain ⟨B,H,hc,heq⟩ := K.head_skip h.feasible σ
    (X.tests_ok s e w (Q w s e) π true h.feasible).trial (X.one_or_marked h hi he)
  obtain ⟨W,hw,hh⟩ := tests_local_bits H
  refine ⟨W,?_,fun c d hn => ?_⟩
  · have hs := X.tests_card s e w (Q w s e) π true
    simp only [↓reduceIte] at hs
    have hd : (Credits.Priority.earlier π e (X.opposing s e w)).card ≤ X.degree s e w :=
      (card_filter_le _ _).trans (X.opposing_card s e w h hi).le
    have := ht.2
    omega
  obtain ⟨h₁,h₂⟩ := hh c d hn
  have he : K.skip true e (X.tests s e w (Q w s e) π true) σ c ↔
      K.skip true e (X.tests s e w (Q w s e) π true) σ d :=
    (heq c).trans (h₂.trans (heq d).symm)
  unfold payment
  split <;> split <;> first | rfl | grind only

/-- The exact size of the union, with one integer summand per demand. -/
theorem corrections_integer :
    Cut.IntegerBill 17 (2 * packingNumber G)
      (fun x => ((X.corrections K Q w true π (Cut.color x) σ).card : ℝ)) := by
  let D := Σ s : X.sites, (X.demands s : Type _)
  let p (i : D) c := X.payment K i.1 i.2 w (Q w i.1 i.2) true π c σ
  have hh (i : D) : ∃ W : Finset V, W.card ≤ 17 ∧ ∀ c d : V → Bool,
      (∀ v ∈ W, c v = d v) → p i c = p i d :=
    X.payment_local K Q w π σ h hi i.2.property
  choose W hW hlocal using hh
  let ι := (Fintype.equivFin D).symm
  let g (i : D) (x : Cube (Fintype.card V)) : ℤ := (p i (Cut.color x)).card
  refine ⟨_,fun j => (W (ι j)).image (Fintype.equivFin V),fun j => g (ι j),?_,
    fun j => card_image_le.trans (hW (ι j)),?_,?_⟩
  · have hc : Fintype.card D = X.sites.card * 2 := by
      simp [D,Fintype.card_sigma,X.two h.feasible]
    have hs : X.sites.card ≤ singleCount F := by simpa using card_le_univ X.sites
    have hp : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
    rw [hc,mul_comm]
    exact_mod_cast Nat.mul_le_mul_left 2 (hs.trans ((Nat.sub_le _ _).trans hp))
  · intro j x y he
    dsimp only [g]
    rw [hlocal (ι j) (Cut.color x) (Cut.color y) (fun v hv => he _ (mem_image_of_mem _ hv))]
  intro x
  dsimp only
  rw [Equiv.sum_comp ι (fun i => (g i x : ℝ)),X.corrections_card K Q w h.feasible]
  unfold D
  rw [Fintype.sum_sigma]
  simp only [g,p,Int.cast_natCast,Nat.cast_sum]
  exact sum_congr rfl fun s _ => (sum_coe_sort _ _).symm

end RegularIndex
end
end Tuza.ColorPlan
