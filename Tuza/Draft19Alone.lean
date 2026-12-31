import Tuza.Draft19Full

/-! ## §19. D′ without other uses of released bases

A D′ addition can be absent, marked, or exterior. Only exterior ones
are registered. Every registered use is then prime, so no restricted
transfer can occur. The residual budget of each unpaired request is 12.
-/
namespace Tuza.ColorPlan.Draft19.Batch
open Finset Sym2 FullCut RegularIndex
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    (hi : C.DistinctInputs) (X : C.RegularIndex)

include B X
omit [Fintype J] in
theorem client_labels : Nonempty (J ↪ Fin (singleCount F)) := by
  choose f hf using fun j => (X.mem _).mp (B.row j).single
  exact ⟨f,fun i j he => B.unique
    ((hf i).symm.trans ((congrArg X.entry he).trans (hf j)))⟩

include h in
theorem client_count : (Fintype.card J : ℝ) ≤ packingNumber G := by
  obtain ⟨f⟩ := B.client_labels X
  have hc := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin] at hc
  have hb := NormalBlocks.group_capacity C
  have hm : F.card ≤ packingNumber G := h.feasible.card_le_nu (triangles_triple G)
  exact_mod_cast (show Fintype.card J ≤ packingNumber G by omega)

include h hi in
theorem alone :
    ∃ (Y : C.MarkBuy) (u : C.MarkTally),
      C.MarkBound Y u 21 (4 * packingNumber G) ∧
      C.tallyWeight u + 12 * B.singlesLeft.card ≤
        86 * Fintype.card J + 14 * C.release.card ∧
      ∀ (K : C.BlockKit) b σ c j T p q, C.Incidence (B.single j) T p q →
        ¬K.secured b σ c T → Disjoint T (Y b σ c) →
          j ∈ B.singlesLeft ∧ T = B.request j := by
  let P : ∀ i : (∅ : Finset (Edges V)), C.TicketSite i.val :=
    fun i => (notMem_empty _ i.property).elim
  have ho : ∀ j, B.single j ∉ (∅ : Finset (Edges V)) := fun j => notMem_empty _
  obtain ⟨R⟩ := B.setup h P (fun i => (notMem_empty _ i.property).elim) ho
  have hp (k : B.Index P) : (R.A.row k).role = .prime := by
    rcases k with i|⟨i,j⟩
    · rw [R.first,(B.use_spec h i).2.2.1]
    exact (notMem_empty _ i.property).elim
  have hnr (t : C.release) : ¬ R.A.restricted18 t := by
    intro hr
    obtain ⟨a,ha⟩ := card_pos.mp
      (show 0 < (R.A.rangeAt t .light).card by rw [hr.2.2.2.2]; decide)
    obtain ⟨k,_,hk,_⟩ := (R.A.belongs t).mp ha
    rw [hp k] at hk
    contradiction
  have ht (j : J) : R.tariff j = 12 := by
    unfold Setup.tariff
    split
    · rw [TicketSheet.tariff18,ite_eq_right (hnr _)]
    rfl
  obtain ⟨Z,v,hZ,hv,hc⟩ := R.prepayments hi ho
  have hr : ∀ k, (R.A.row k).role = .both → (R.A.row k).local18 Z := by
    intro k hk
    rw [hp k] at hk
    contradiction
  obtain ⟨Y,u,hs⟩ := R.assembly.simultaneous18 h hi R.separate hr hZ
  refine ⟨Y,u,hs.localCount.relax (by decide) ?_,?_,?_⟩
  · obtain ⟨labels⟩ := B.labels X h
    linarith only [B.client_count h X,Draft22.terms18 h R.assembly labels]
  · have hz : (∑ i, (P i).fee : ℚ) = 0 :=
      sum_eq_zero (fun i _ => (notMem_empty _ i.property).elim)
    simp only [hz,ht,sum_const,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      Rat.cast_zero,add_zero] at hv
    unfold Draft22.input18 at hv
    linarith only [hv,hs.cost]
  intro K b σ c j T p q I hn hd
  exact (hc K b σ c j T p q I hn).resolve_left
    (fun ha => R.handled_after hi hs hn ha hd)

end
end Tuza.ColorPlan.Draft19.Batch
