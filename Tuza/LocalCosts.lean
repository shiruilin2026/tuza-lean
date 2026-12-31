import Tuza.Rectangles

/-!
# Local cover accounting for the residual family

Buy the necessary triangle edges, at least one edge of the central triangle,
and one page cover for each of the three opposite pages.
-/

namespace Tuza
open Finset Sym2

variable {E : Type*} [DecidableEq E] {H T : Finset (Finset E)} {F R : GroupFamily E}
  {t u v : Finset E} {e f : E} {g : PageGroup E} {k : ℕ}

def LocalCoverAt (T : Finset (Finset E)) (R : GroupFamily E) (t : Finset E) (k : ℕ) : Prop :=
  ∃ C : Finset E, C.card ≤ k ∧
    ∀ u ∈ T, ¬Disjoint (touched R u) (touched R t) → ∃ e ∈ u, e ∈ C

def HardOpposite (T : Finset (Finset E)) (t : Finset E) (g : PageGroup E) : Prop :=
  ∀ v ∈ g, Disjoint t v → HardPage T v

noncomputable def hardBooks (T : Finset (Finset E)) (F : GroupFamily E) (t : Finset E) :
    GroupFamily E := by
  classical
  exact (touched F t).filter (HardOpposite T t)

theorem mem_hardBooks : g ∈ hardBooks T F t ↔ g ∈ touched F t ∧ HardOpposite T t g := by
  classical
  simp [hardBooks]

theorem hardBooks_subset (T : Finset (Finset E)) (F : GroupFamily E) (t : Finset E) :
    hardBooks T F t ⊆ touched F t := fun _ hg => (mem_hardBooks.mp hg).1

theorem IsOptimal.local_account (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : R ⊆ F) (ht : t ∈ residual H F R) (S : Finset E) (hne : ¬Disjoint t S)
    (hbuy : ∀ e ∈ t, Necessary (residual H F R) F t e → e ∈ S) :
    LocalCoverAt (residual H F R) R t
      (S.card + 3 + (hardBooks (residual H F R) F t).card) := by
  classical
  let A := touched F t
  let T := residual H F R
  have ha := (mem_residual.mp ht).2.1
  have hA : A.card = 3 := (h.avoidable_structure h3 (mem_residual.mp ht).1 ha).1
  have hsel (g) (hg : g ∈ A) : ∃ C : Finset E,
      C.card ≤ 1 + (if HardOpposite T t g then 1 else 0) ∧
        ∃ v ∈ g, Disjoint t v ∧ PageCover T v C := by
    by_cases hh : HardOpposite T t g
    · have hgF := (mem_filter.mp hg).1
      obtain ⟨v, hv, hd⟩ := ha _ hgF
      refine ⟨v \ core F, ?_, v, hv, hd, ?_⟩
      · rw [ite_eq_left hh]
        exact h.feasible.two_outside_core h3 hgF hv
      intro u hu hu'
      obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hu'
      exact ⟨e, he, mem_sdiff.mpr
        ⟨he', disjoint_left.mp (mem_residual.mp hu).2.1.disjoint_core he⟩⟩
    · have hn := hh
      unfold HardOpposite HardPage at hn
      push Not at hn
      obtain ⟨v,hv,hd,C,hc,hcov⟩ := hn
      exact ⟨C, by simp [hh,hc],v,hv,hd,hcov⟩
  let c (g : PageGroup E) := if hg : g ∈ A then (hsel g hg).choose else ∅
  have hc (g) (hg : g ∈ A) : (c g).card ≤ 1 + (if HardOpposite T t g then 1 else 0) ∧
      ∃ v ∈ g, Disjoint t v ∧ PageCover T v (c g) := by
    simpa [c,hg] using (hsel g hg).choose_spec
  refine ⟨S ∪ A.biUnion c, ?_, ?_⟩
  · rw [Nat.add_assoc]
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    calc
      _ ≤ ∑ g ∈ A, (c g).card := card_biUnion_le
      _ ≤ ∑ g ∈ A, (1 + if HardOpposite T t g then 1 else 0) :=
        sum_le_sum fun g hg => (hc g hg).1
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter (HardOpposite T t) (fun _ => 1),
          sum_const, sum_const, hA]
        simp [hardBooks, A, T]
  intro u hu hshare
  rw [← not_disjoint_iff]
  intro hd
  have hus := (disjoint_union_right.mp hd).1
  have hne' : u ≠ t := by rintro rfl; contradiction
  have huv : Avoidable F (t ∪ u) := by
    intro i hi
    by_cases him : i ∈ A
    · obtain ⟨v, hv, hvt, hcov⟩ := (hc i him).2
      refine ⟨v, hv, disjoint_union_left.mpr ⟨hvt, ?_⟩⟩
      by_contra hh
      obtain ⟨e, he, he'⟩ := hcov u hu hh
      exact disjoint_left.mp hd he (mem_union_right _ (mem_biUnion.mpr ⟨i,him,he'⟩))
    · have hdi : Disjoint t (support i) := by
        by_contra hh
        exact him (mem_filter.mpr ⟨hi,hh⟩)
      obtain ⟨v, hv, hvu⟩ := (mem_residual.mp hu).2.1 _ hi
      exact ⟨v,hv,disjoint_union_left.mpr ⟨hdi.mono_right (subset_support hv),hvu⟩⟩
  by_cases htu : Disjoint t u
  · obtain ⟨g, hgu, hgt⟩ := not_disjoint_iff.mp hshare
    have hgf := hs (mem_filter.mp hgu).1
    have hsh : ¬Disjoint (touched F t) (touched F u) :=
      not_disjoint_iff.mpr ⟨g, mem_filter.mpr ⟨hgf,(mem_filter.mp hgt).2⟩,
        mem_filter.mpr ⟨hgf,(mem_filter.mp hgu).2⟩⟩
    exact h.shared_book h3 (mem_residual.mp ht).1 ha (mem_residual.mp hu).1
      (mem_residual.mp hu).2.1 htu hsh huv
  obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp htu
  exact disjoint_left.mp hus he' (hbuy _ he ⟨u, hu, hne', he', huv⟩)

/-- Negating the existence of any local cover at the specified price. -/
def NoLocal (T : Finset (Finset E)) (R : GroupFamily E) (k : ℕ) : Prop :=
  ∀ t ∈ T, ¬LocalCoverAt T R t k

theorem LocalCoverAt.mono {j} (h : LocalCoverAt T R t k) (hk : k ≤ j) :
    LocalCoverAt T R t j := by
  obtain ⟨C, hc, hm⟩ := h
  exact ⟨C, hc.trans hk, hm⟩

theorem IsOptimal.local_threshold (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (hn : NoLocal (residual H F R) R k) (ht : t ∈ residual H F R) (S : Finset E)
    (hne : ¬Disjoint t S)
    (hbuy : ∀ e ∈ t, Necessary (residual H F R) F t e → e ∈ S) :
    k < S.card + 3 + (hardBooks (residual H F R) F t).card := by
  exact lt_of_not_ge fun hle => hn _ ht ((h.local_account h3 hs ht S hne hbuy).mono hle)

theorem IsOptimal.some_hard (h : IsOptimal H F) (h3 : TripleSystem H) (hs : R ⊆ F)
    (hn : NoLocal (residual H F R) R 6) (ht : t ∈ residual H F R) :
    (hardBooks (residual H F R) F t).Nonempty := by
  obtain ⟨a, ha⟩ := h3.ne (mem_residual.mp ht).1
  have hle := h.local_threshold h3 hs hn ht t (not_disjoint_iff.mpr ⟨a,ha,ha⟩)
    (fun _ he _ => he)
  rw [h3 _ (mem_residual.mp ht).1] at hle
  exact card_pos.mp (by omega)

theorem NoLocal.mono {j} (h : NoLocal T R k) (hj : j ≤ k) : NoLocal T R j :=
  fun t ht hcov => h t ht (hcov.mono hj)

theorem IsOptimal.all_hard_of_not_necessary (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : R ⊆ F) (hn : NoLocal (residual H F R) R 7) (ht : t ∈ residual H F R)
    (he : e ∈ t) (hne : ¬Necessary (residual H F R) F t e) :
    ∀ g ∈ touched F t, HardOpposite (residual H F R) t g := by
  have hc : (t.erase e).card = 2 := by
    rw [card_erase_of_mem he,h3 _ (mem_residual.mp ht).1]
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (t.erase e).card)
  have hle := h.local_threshold h3 hs hn ht (t.erase e)
    (not_disjoint_iff.mpr ⟨a,(mem_erase.mp ha).2,ha⟩) (fun f hf hnf =>
      mem_erase.mpr ⟨fun heq => hne (heq ▸ hnf),hf⟩)
  have ht3 := (h.avoidable_structure h3 (mem_residual.mp ht).1 (mem_residual.mp ht).2.1).1
  have hh := eq_of_subset_of_card_le (hardBooks_subset (residual H F R) F t) (by omega)
  intro i hi
  rw [← hh] at hi
  exact (mem_hardBooks.mp hi).2

theorem IsOptimal.two_necessary (h : IsOptimal H F) (h3 : TripleSystem H)
    (hs : R ⊆ F) (hn : NoLocal (residual H F R) R 7) (ht : t ∈ residual H F R) :
    ∃ e ∈ t, ∃ f ∈ t, e ≠ f ∧
      Necessary (residual H F R) F t e ∧ Necessary (residual H F R) F t f := by
  classical
  let N := t.filter (Necessary (residual H F R) F t)
  have hsize : (hardBooks (residual H F R) F t).card ≤ 3 :=
    (card_le_card (hardBooks_subset _ _ _)).trans
      (h.avoidable_structure h3 (mem_residual.mp ht).1 (mem_residual.mp ht).2.1).1.le
  have hne : N.Nonempty := by
    obtain ⟨a,ha⟩ := h3.ne (mem_residual.mp ht).1
    by_contra hem
    have hh := h.local_threshold h3 hs hn ht {a}
      (not_disjoint_iff.mpr ⟨a,ha,mem_singleton_self _⟩)
      (fun b hb hnb => False.elim (hem ⟨b, mem_filter.mpr ⟨hb,hnb⟩⟩))
    rw [card_singleton] at hh
    omega
  obtain ⟨a,ha⟩ := hne
  have hh := h.local_threshold h3 hs hn ht N
    (not_disjoint_iff.mpr ⟨a,(mem_filter.mp ha).1,ha⟩)
    (fun _ hb hnb => mem_filter.mpr ⟨hb,hnb⟩)
  obtain ⟨e,he,f,hf,hne⟩ := one_lt_card.mp (by omega : 1 < N.card)
  exact ⟨e, (mem_filter.mp he).1, f, (mem_filter.mp hf).1, hne,
    (mem_filter.mp he).2, (mem_filter.mp hf).2⟩

theorem HardPage.used (h : HardPage T v) : ∃ t ∈ T, ¬Disjoint t v := by
  by_contra! hall
  exact h ⟨∅, by simp, fun _ ht hhit => False.elim (hhit (hall _ ht))⟩

theorem IsOptimal.swap_hard (h : IsOptimal H F) (h3 : TripleSystem H)
    (ht : t ∈ residual H F R) (hg : g ∈ touched F t)
    (hv : v ∈ g) (hhit : ¬Disjoint t v)
    (ho : HardOpposite (residual H F R) t g) :
    ∃ u ∈ residual H F R, g ∈ touched F u ∧ Disjoint u v ∧
      ∃ w ∈ g, ¬Disjoint u w ∧ HardPage (residual H F R) w := by
  have hgf := (mem_filter.mp hg).1
  have hgc := (mem_filter.mp ((h.avoidable_structure h3 (mem_residual.mp ht).1
    (mem_residual.mp ht).2.1).2.1 hg)).2
  obtain ⟨w,hw,htw⟩ := (mem_residual.mp ht).2.1 g hgf
  have hhard := ho _ hw htw
  obtain ⟨u, hu, huw⟩ := hhard.used
  have hgu : g ∈ touched F u :=
    mem_filter.mpr ⟨hgf, fun hdu => huw (hdu.mono_right (subset_support hw))⟩
  refine ⟨u, hu, hgu, ?_, w, hw, huw, hhard⟩
  have hne : v ≠ w := fun he => hhit (he ▸ htw)
  have hpair : ({v,w} : PageGroup E) = g :=
    eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hw))
      (by rw [card_pair hne, hgc])
  obtain ⟨a,ha,had⟩ := (mem_residual.mp hu).2.1 _ hgf
  rw [← hpair, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact had
  · contradiction

end Tuza
