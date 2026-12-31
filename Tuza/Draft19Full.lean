import Tuza.Draft19Duties

/-! ## All three D′ cases, the ungrouped G/Z sides and the guarded §18 sheet

The prepayments and purchases on old short lists are counted separately.
The latter are adjoined after the substitutions. A single guarded register
contains the contributions of all G tickets together with every D′ use.
The remaining requests have their exact prices and complementary duties. -/
namespace Tuza.ColorPlan.Draft19
open Finset Sym2 FullCut Tuza.Requests
open scoped BigOperators Classical
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Edges V} {e f g k r : Sym2 V}
namespace Batch
variable {J : Type*} [Fintype J] (B : Batch C J) (h : IsOptimal (triangles G) F)
    {i j k : J}
variable {E : Finset (Edges V)} (P : ∀ i : E, C.TicketSite i.val)
    (hn : ∀ i j, ((P i).request j).role ≠ .prime)
    (ho : ∀ j, B.single j ∉ E)

variable {U : Finset (Edges V)} {red : Edges V → Sym2 V}
    (A : ∀ i : U, Front C i.val (red i.val)) (N M : U → Tuza.Requests.Neighbor)

def requests := B.singlesLeft.image B.request

def unmatched := B.singlesLeft.filter (fun j => ¬∃ i, (A i).requested (B.request j))

theorem distinct_requests : Set.InjOn B.request ↑B.singlesLeft := by
  intro i hi j _ he
  exact by_contra fun hn => (mem_filter.mp hi).2
    (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),i,j,hn,rfl,he.symm⟩)

namespace Setup
variable {B P h} (R : B.Setup h P) (hi : C.DistinctInputs)

theorem cancel (hr : Set.InjOn red ↑U) :
    (∑ T ∈ B.requests, dueFrom A B.requests T) +
      (∑ j ∈ B.unmatched A, R.tariff j) ≤ ∑ j ∈ B.singlesLeft, R.tariff j := by
  rw [requests,sum_image B.distinct_requests,unmatched,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i hu
    have hz : dueFrom A B.requests (B.request j) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      exact by_contra fun hn => hu ⟨i,(A i).invoice_ne_zero _ hn⟩
    rw [requests] at hz
    rw [hz,zero_add]
  rw [add_zero]
  refine (no_double_charge A _ h hr _).2.trans ?_
  rcases R.tariff_values j with he|he
  · exact he.ge
  rw [he]
  norm_num

theorem handled_after {X Y : C.MarkBuy} {x y : C.MarkTally} {d : ℕ} {n : ℝ}
    (H : R.assembly.Settled18 h (R.A.guard18 h hi) X x d n Y y)
    {K : C.BlockKit} {b σ c} (hn : ¬K.secured b σ c T) (hm : R.handled hi X b σ c T) :
    ¬Disjoint T (Y b σ c) := by
  rcases hm with hs|⟨j,rfl,hj⟩|⟨a,rfl⟩
  · exact H.retained b σ c T hs
  · exact H.contact b σ c j hj
  exact H.request K b σ c a hn

theorem local_guard {X Y : C.MarkBuy} (hxy : ∀ σ c, X true σ c ⊆ Y true σ c)
    (hx : ∀ i j, ((P i).request j).role = .both → ((P i).request j).local18 X) :
    ∀ j, (R.A.row j).role = .both → (R.A.row j).local18 Y := by
  rintro (i|⟨i,j⟩)
  · rw [R.first,(B.use_spec h i).2.2.1]
    intro he
    contradiction
  rw [R.other]
  intro hj
  rcases hx i j hj with hh|hh|⟨u,hu,hw⟩
  · exact .inl hh
  · exact .inr (.inl (fun σ c ha hb => hxy σ c (hh σ c ha hb)))
  exact .inr (.inr ⟨u,hu,fun σ c => (hw σ c).trans (hxy σ c)⟩)

set_option maxHeartbeats 900000 in
theorem all_payments {X : C.MarkBuy} {x : C.MarkTally} {d : ℕ} {n : ℝ}
    (ho : ∀ i, B.single i ∉ E)
    (hr : Set.InjOn red ↑U)
    (ht : ∀ (i : U) T b c, (A i).ticket.Due T b c →
      ∃ j : E, (P j).Due T b c)
    (hx : ∀ i j, ((P i).request j).role = .both → ((P i).request j).local18 X)
    (hl : C.MarkBound X x d n) :
    ∃ (Y : Draw19 U → C.MarkBuy) (u : Draw19 U → C.MarkTally),
      (∀ s, C.MarkBound (Y s) (u s) (max d 21)
        (n + Fintype.card J + C.release.card + R.assembly.terms + 2 * U.card)) ∧
      (𝔼 s, C.tallyWeight (u s)) + outgoing A B.requests N M +
        ((∑ j ∈ B.unmatched A, R.tariff j : ℚ) : ℝ) ≤
        C.tallyWeight x + 14 * C.release.card + 86 * (Fintype.card J + (U.card : ℝ)) +
        ((∑ i, (P i).fee : ℚ) : ℝ) - ((∑ i, (A i).ticket.fee : ℚ) : ℝ) ∧
      ∀ s b σ c (K : C.BlockKit) T, ¬K.secured b σ c T → Disjoint T (Y s b σ c) →
        ¬R.handled hi X b σ c T ∧
        (∀ i : E, ¬(P i).Due T b c) ∧
        (∀ (i : U) p q, C.Incidence i.val T p q →
          uncovered A B.requests N M i b s T) ∧
        ∀ j p q, C.Incidence (B.single j) T p q →
          j ∈ B.unmatched A ∧ T = B.request j := by
  obtain ⟨Z,v,hZ,hv,hc⟩ := R.prepayments hi ho
  let V₀ : C.MarkBuy := fun b σ c => X b σ c ∪ Z b σ c
  have hlocal := R.local_guard (Y := V₀) (fun _ _ => subset_union_left) hx
  obtain ⟨L,w,H⟩ := R.assembly.simultaneous18 h hi R.separate hlocal (hl.union hZ)
  obtain ⟨Y,u,hY,hu,hpair⟩ := pool A B.requests N M h
  refine ⟨fun s b σ c => L b σ c ∪ Y s b σ c,fun s b σ c => w b σ c + u s b σ c,
    fun s => (H.localCount.union (hY s)).relax (by omega) le_rfl,?_,?_⟩
  · have hb := (Rat.cast_le (K := ℝ)).mpr (R.cancel A hr)
    rw [Rat.cast_add] at hb
    have hw : C.tallyWeight w ≤ C.tallyWeight x + C.tallyWeight v +
        RegularIndex.Draft22.input18 R.assembly + 14 * C.release.card := by
      have hw := H.cost
      rw [C.tally_add] at hw
      unfold RegularIndex.Draft22.input18
      linarith only [hw]
    simp only [C.tally_add,expect_add_distrib,Fintype.expect_const]
    linarith only [hv,hw,hu,hb]
  intro s b σ c K T hn hd
  obtain ⟨hL,hY⟩ := disjoint_union_right.mp hd
  have hm : ¬R.handled hi V₀ b σ c T := fun ha => R.handled_after hi H hn ha hL
  have hP (i : E) : ¬(P i).Due T b c := by
    rintro ⟨j,rfl,hj⟩
    have hhit := H.contact b σ c (.inr ⟨i,j⟩)
    rw [R.other] at hhit
    exact hhit hj hL
  have hq := hpair s K b σ c T hn hY
  refine ⟨fun ha => hm (R.handled_mono hi ha subset_union_left),hP,?_,?_⟩
  · intro i p q I
    exact ((hq i).2 p q I).resolve_left fun ha => by
      obtain ⟨j,hj⟩ := ht i T b c ha
      exact hP j hj
  intro j p q I
  obtain ⟨hj,rfl⟩ := (hc K b σ c j T p q I hn).resolve_left
    fun ha => hm (R.handled_mono hi ha subset_union_right)
  refine ⟨mem_filter.mpr ⟨hj,?_⟩,rfl⟩
  rintro ⟨i,hi⟩
  exact (hq i).1 hi (mem_image_of_mem _ hj)

end Setup
end Batch
end
end Tuza.ColorPlan.Draft19
