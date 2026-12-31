import Tuza.TicketConditional

/-! # The union of unconditional and conditional ticket requirements -/
namespace Tuza.Tickets.Tests
open Finset
open Tuza.Credits (N halfPow)
noncomputable section
variable {V : Type*} [DecidableEq V] {D : Tests V} {A S B T : Finset V}

structure Fresh (D : Tests V) (S A : Finset V) : Prop where
  left : ∀ a ∈ A, a ≠ D.b
  right : ∀ a ∈ A, a ≠ D.x
  separate : Disjoint S A
  tips : ∀ a ∈ S, D.tip a ∉ A

omit [DecidableEq V] in
theorem Fresh.mono (H : D.Fresh S A) (hs : T ⊆ S) (ha : B ⊆ A) : D.Fresh T B :=
  ⟨fun _ h => H.left _ (ha h),fun _ h => H.right _ (ha h),H.separate.mono hs ha,
    fun _ h hv => H.tips _ (hs h) (ha hv)⟩

theorem Fresh.union (H : D.Fresh S A) (J : D.Fresh S B) : D.Fresh S (A ∪ B) :=
  ⟨fun v hv => (mem_union.mp hv).elim (H.left v) (J.left v),
    fun v hv => (mem_union.mp hv).elim (H.right v) (J.right v),
    disjoint_union_right.mpr ⟨H.separate,J.separate⟩,
    fun v hv ht => (mem_union.mp ht).elim (H.tips v hv) (J.tips v hv)⟩

omit [DecidableEq V] in
theorem Fresh.empty (D : Tests V) (S : Finset V) : D.Fresh S ∅ :=
  ⟨by simp,by simp,by simp,by simp⟩

variable [Fintype V] (D)

private theorem recurrence (n : ℕ) : N (n+2) = N n / 2 := by
  unfold N
  rw [show (n+2)/2 = n/2+1 by omega,show (n+2)%2 = n%2 by omega,Credits.halfPow_succ]
  ring

theorem quiet_mass (H : D.Valid S) : N S.card / 2 ≤ mass (D.quiet S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simpa [N,halfPow,mass,quiet] using D.crossing_mass.ge
    let U := S.erase a
    have hU : U ⊆ S := erase_subset _ _
    have hS : S = insert a U := (insert_erase ha).symm
    have hcard : S.card = U.card + 1 := (card_erase_add_one ha).symm
    by_cases hy : D.tip a ∈ U
    · let T := U.erase (D.tip a)
      have hT : T ⊂ U := erase_ssubset hy
      have hT' : T ⊂ S := hT.trans (erase_ssubset ha)
      have hh := ih T hT' (H.mono hT'.1)
      have hu : U = insert (D.tip a) T := (insert_erase hy).symm
      have hs : S = insert a (insert (D.tip a) T) := hS.trans (congrArg (insert a) hu)
      have hx : S.card = T.card + 2 := by
        rw [hcard,show U.card = T.card + 1 from (card_erase_add_one hy).symm]
      rw [hx,recurrence,hs,D.reciprocal (hs ▸ H)
        (fun h => notMem_erase a S (hT.1 h)) (notMem_erase _ _) rfl]
      exact div_le_div_of_nonneg_right hh (by norm_num)
    have hh := ih U (erase_ssubset ha) (H.mono hU)
    rw [hcard,hS]
    refine le_trans ?_ (D.single (hS ▸ H) (notMem_erase _ _) hy)
    linarith only [hh,Credits.N_step U.card,Credits.N_le U.card]

theorem unpaired_mass (H : D.Valid S) (hn : ∀ a ∈ S, D.tip a ∉ S) :
    (3/4 : ℚ)^S.card / 2 ≤ mass (D.quiet S) := by
  induction S using Finset.induction_on with
  | empty => simpa [mass,quiet] using D.crossing_mass.ge
  | @insert a S ha ih =>
    have hs : S ⊆ insert a S := subset_insert _ _
    have hh := ih (H.mono hs) fun _ h ht => hn _ (hs h) (hs ht)
    have hq := D.single H ha (fun ht => hn a (mem_insert_self _ _) (hs ht))
    rw [card_insert_of_notMem ha,pow_succ]
    linarith only [hh,hq]

def idle (S A : Finset V) (c : V → Bool) :=
  D.quiet S c ∧ ∀ a ∈ A, ¬D.active a c

def pay (S A : Finset V) (c : V → Bool) :=
  D.cross c ∧ ((∃ a ∈ S, D.need a c) ∨ ∃ a ∈ A, D.active a c)

theorem idle_mass (H : D.Fresh S A) :
    mass (D.idle S A) = halfPow A.card * mass (D.quiet S) := by
  have hp (v) (hv : v ∈ A) := D.quiet_fixed (H.left v hv) (H.right v hv)
    (disjoint_right.mp H.separate hv) (fun a ha he => H.tips a ha (he.symm ▸ hv))
  have hb : D.b ∉ A := fun hm => H.left _ hm rfl
  simpa only [mass,neg_spin,idle,active] using spins D.b A (fun a => !D.side a) hb hp

theorem payment_mass (H : D.Fresh S A) :
    mass (D.pay S A) = 1 / 2 - halfPow A.card * mass (D.quiet S) := by
  let E := fun c => (∃ a ∈ S, D.need a c) ∨ ∃ a ∈ A, D.active a c
  have he : (fun c => D.cross c ∧ ¬ E c) = D.idle S A := by
    ext c
    simp [idle,quiet,E,and_assoc]
  have hu := partition D.cross E
  rw [he,D.idle_mass H,D.crossing_mass] at hu
  exact eq_sub_of_add_eq hu

theorem payment_bound (H : D.Valid S) (E : D.Fresh S A) :
    mass (D.pay S A) ≤ (1 - halfPow A.card * N S.card) / 2 := by
  rw [D.payment_mass E]
  linarith only [mul_le_mul_of_nonneg_left (D.quiet_mass H) (Credits.halfPow_nonneg A.card)]

theorem unpaired_bound (H : D.Valid S) (E : D.Fresh S A) (hn : ∀ a ∈ S, D.tip a ∉ S) :
    mass (D.pay S A) ≤ (1 - halfPow A.card * (3/4 : ℚ)^S.card) / 2 := by
  rw [D.payment_mass E]
  linarith only [mul_le_mul_of_nonneg_left (D.unpaired_mass H hn) (Credits.halfPow_nonneg A.card)]

end
end Tuza.Tickets.Tests
