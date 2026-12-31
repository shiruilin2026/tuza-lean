import Tuza.Draft18Batch
import Tuza.Draft19Register

/-! # Simultaneous G/Z, D′ and conditional users on one register

This extends the Section 19 register to include the Section 17
double-use adjustment, and gives the exact rule for the restricted
transfer. A mixed base with a G use is never restricted. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J H : Type*} [Fintype J] [Fintype H] {E : Finset (Edges V)}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    (P : ∀ i : E, C.TicketSite i.val)
    (W : C.TicketSheet H)
    (B : C.PrimeBatch J)
    (ho : Fresh P W) (hp : Late P)
    (he : ∀ i, B.single i ∉ E) (hd : ∀ i j, B.contact i ≠ (W.row j).contact)
    (hn : ∀ j, (W.row j).role ≠ .prime) (hs : W.Separate)
    {X : C.MarkBuy} {x : C.MarkTally} {d : ℕ} {n : ℝ}

def all18 (ho : Fresh P W) (he : ∀ i, B.single i ∉ E)
    (hd : ∀ i j, B.contact i ≠ (W.row j).contact) :=
  B.merge h (attach h P W ho) (no_collision h P W B ho he hd)

def allowance18 (ho : Fresh P W) (he : ∀ i, B.single i ∉ E)
    (hd : ∀ i j, B.contact i ≠ (W.row j).contact) (i : J) :=
  (all18 h P W B ho he hd).tariff18 (.inl i)

include ho he hd hp

theorem mixed18 {i : J} {k : E} {j : (P k).contacts}
    (heq : (B.row h i).book = ((P k).request j).book) :
    allowance18 h P W B ho he hd i = 12 := by
  let L := all18 h P W B ho he hd
  have hz : (L.rangeAt (L.row (.inl i)).book .late).Nonempty :=
    ⟨((P k).request j).a,(L.belongs _).mpr ⟨.inr (.inl ⟨k,j⟩),heq.symm,hp _ _,rfl⟩⟩
  have hh : ¬ L.restricted18 (L.row (.inl i)).book := fun hr => hz.ne_empty hr.2.1
  exact ite_eq_right hh

include hs hn

set_option maxHeartbeats 620000 in
theorem guarded18
    (hx : ∀ j, (W.row j).role = .both → (W.row j).local18 X)
    (hl : C.MarkBound X x d n) :
    let L := all18 h P W B ho he hd
    ∃ (Y : C.MarkBuy) (u : C.MarkTally) (S : L.Assembly B.pairs),
      S.Settled18 h (L.guard18 h hi) X x d n Y u ∧ L.Separate ∧
      C.MarkBound Y u (max d 21) (n + C.release.card + 3 * B.pairs.card) ∧
      C.tallyWeight u + ((∑ i ∈ B.singlesLeft, allowance18 h P W B ho he hd i : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + 28 * Fintype.card J +
        ((∑ i, (P i).fee : ℚ) : ℝ) + ((∑ j, (W.row j).role.rate : ℚ) : ℝ) ∧
      (∀ b σ c T, W.safe W.plain X b σ c T → ¬Disjoint T (Y b σ c)) ∧
      (∀ b σ c j, (W.row j).required b c → ¬Disjoint (W.row j).contact (Y b σ c)) ∧
      (∀ b σ c (i : E) T, (P i).Due T b c → ¬Disjoint T (Y b σ c)) ∧
      (∀ (K : C.BlockKit) b σ c i, B.request i ∈ B.pairs →
        ¬K.secured b σ c (B.request i) → ¬Disjoint (B.request i) (Y b σ c)) ∧
      ∀ (K : C.BlockKit) b σ c i, ¬K.secured b σ c (B.contact i) →
        ¬Disjoint (B.contact i) (Y b σ c) := by
  let A := attach h P W ho
  have hf := no_collision h P W B ho he hd
  let L := B.merge h A hf
  have hnp := no_prime h P W ho hp hn
  have hsep := B.merge_separate h A hf (separated h P W ho hp hs)
  have hloc : ∀ j, (L.row j).role = .both → (L.row j).local18 X := by
    rintro (i|i|i)
    · change (B.row h i).role = .both → _
      rw [B.row_prime]
      intro hh
      contradiction
    · change ((P i.1).request i.2).role = .both → _
      rw [hp]
      intro hh
      contradiction
    exact hx i
  obtain ⟨S,ho',hr,ht⟩ := B.assembled h A hnp hf
  obtain ⟨Y,t,H⟩ := S.simultaneous18 h hi hsep hloc hl
  refine ⟨Y,t,S,H,hsep,H.localCount.relax le_rfl (add_le_add le_rfl ?_),?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast ht
  · have hw := H.cost
    have hleftrows : (B.merge h A hf).unpairedRows = B.singlesLeft.image Sum.inl := by
      ext j
      rw [B.merge_left h A hnp hf]
      simp only [mem_image]
    rw [hleftrows,sum_image Sum.inl_injective.injOn,
      Fintype.sum_sum_type,ho',Nat.cast_zero,mul_zero,add_zero] at hw
    have hleft : (∑ i : J, ((B.merge h A hf).row (.inl i)).role.rate) =
        Fintype.card J * (28 : ℚ) := by
      change (∑ i : J, (B.row h i).role.rate) = _
      simp [B.row_prime,TicketRole.rate]
    rw [hleft,Fintype.sum_sum_type] at hw
    simp only [A,PrimeBatch.merge,attach,Sum.elim_inl,Sum.elim_inr,TicketSite.charge,
      Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      mul_comm (Fintype.card J : ℝ),← add_assoc] at hw
    exact hw
  · intro b σ c T hT
    have hg := B.merge_safe h A hf (safe h P W ho hp hT)
    apply H.retained
    cases b
    · exact hg
    obtain ⟨e,het,hex,hc⟩ := hg
    refine ⟨e,het,hex,?_⟩
    intro j hj
    exact hc j ⟨hj.1,hj.2.1,hj.2.2.1,by simp [TicketSheet.plain]⟩
  · exact fun b σ c j => H.contact b σ c (.inr (.inr j))
  · rintro b σ c i T ⟨j,rfl,hj⟩
    exact H.contact b σ c (.inr (.inl ⟨i,j⟩)) hj
  · intro K b σ c i hm
    have hq := H.request K b σ c ⟨_,hm⟩
    rw [hr] at hq
    exact hq
  intro K b σ c i hm
  have hh := H.contact b σ c (.inl i)
  change (B.row h i).required b c → ¬Disjoint (B.row h i).contact (Y b σ c) at hh
  rw [← B.row_contact h i] at hm ⊢
  exact hh ⟨(B.row h i).activated h.feasible hm,by simp [B.row_prime]⟩

end
end Tuza.ColorPlan.Draft19
