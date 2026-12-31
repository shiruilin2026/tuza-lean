import Tuza.Direct22Cancel

/-! ## §22. Sufficiency of the actual choices on the contact lists -/
namespace Tuza.ColorPlan.RegularIndex.Direct22
open Finset Sym2 FullCut Tuza.Requests Tickets
open Draft14 (Coin)
open MultipleRow (Head16 chance16 trigger16 billed16 heads16 total16 price16 triggered16)
open Credits (bit)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {S T R W : Edges V}
    {f g m a p e l r : Sym2 V} {X : C.RegularIndex}
    {i : Fin (singleCount F)} {K : C.BlockKit}
    {J : Type j} [Fintype J] {A : C.TicketSheet J} {D : A.Reserve}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {U : C.MarkBuy}


open Draft14 Draft14.Direct20 Draft19
namespace Groups
variable {h : IsOptimal (triangles G) F} {hi : C.DistinctInputs}
    {P : X.Plans} {D₀ : Direct20.Policy X} {L : Groups X} {R₀ : Direct20.Book D₀ h K P}
    {O : L.other → Omission V} {q : L.other → ℝ}

theorem terms (L : Groups X) {N : ∀ i : L.sites, C.TicketSite i.val}
    (Z : L.batch.Setup h N) :
    6 * (L.other.card : ℝ) + C.scarceSites.card + 4 * Fintype.card (↥L.primes) +
        C.release.card + Z.assembly.terms + 2 * L.gz.card +
        (6 * L.other.card + 3/2 * L.repeated.card) ≤ 16 * packingNumber G := by
  obtain ⟨labels⟩ := L.batch.labels X h
  have ht := Draft22.terms18 h Z.assembly labels
  have hb : singleCount F ≤ packingNumber G := (Nat.sub_le _ _).trans
    (h.feasible.card_le_nu (triangles_triple G))
  have hl : L.primes.card + (L.other.card + L.repeated.card + L.gz.card) ≤ packingNumber G := by
    rw [←L.counts]
    exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact hb)
  have hs : C.scarceSites.card ≤ packingNumber G := by
    have hh := card_le_univ (team X)
    rw [team_size,X.main_card,Fintype.card_fin] at hh
    omega
  rw [Fintype.card_coe]
  have hu : (L.primes.card : ℝ) + (L.other.card + (L.repeated.card : ℝ) + L.gz.card) ≤
      packingNumber G := by exact_mod_cast hl
  linarith only [ht,hu,Nat.cast_le (α := ℝ) |>.mpr hs,
    Nat.cast_nonneg (α := ℝ) L.primes.card,Nat.cast_nonneg (α := ℝ) L.gz.card,
    Nat.cast_nonneg (α := ℝ) L.repeated.card]

variable (L : Groups X) (W₀ : Wire X) (h : IsOptimal (triangles G) F)
    (K : C.BlockKit) (P : X.Plans)
    (N : Edges V → Tuza.Requests.Neighbor) (O : L.other → Omission V)
    (q : L.other → ℝ) (long : Fin (singleCount F) → Edges V → Prop)
    (v₀ : JointDraw V → Supply F) (M : JointDraw V → Coin V → X.Orders)

structure Choices : Prop where
  ready : L.ready N W₀ h
  rows : ∀ i : L.other, Nonempty (Pay.{v,v} K i.val (O i) (q i))
  mean : MeanSupply X (early X) v₀
  sole : L.c4 O (W₀.policy h)
  price : (∑ i, q i) + (𝔼 w, 𝔼 s, X.totalOrders P (M w s)) + (W₀.policy h).price ≤
    86 * L.other.card + L.credit N
  secure : ∀ w s b, ∀ i ∈ late X, ∀ T e k, C.Incidence (X.entry i) T e k →
    (W₀.policy h).owed P v₀ long w s i T b → L.remaining N O w s b T →
    X.ToRegular i T ∧ X.fulfills i T (M w s) b

private theorem addCosts (x y m q u g z p a b e d t j r n : ℝ)
    (hv : z + e = p + a + b) (hw : q + m + p ≤ 86 * d + e)
    (hb : x + y + u - g - t ≤ q + 86 * r) :
    x + y + m + z + u - g - t + 86 * (j + n) ≤ 86 * (j + (d + r + n)) + a + b := by
  linarith

set_option maxHeartbeats 2000000 in
theorem assemble (hi : C.DistinctInputs)
    (H : L.Choices W₀ h K P N O q long v₀ M) :
    ∃ (R₀ : Direct20.Book (W₀.policy h) h K P) (A : Finset C.scarceSites),
        (W₀.policy h).permitted A ∧ R₀.remaining A long 21 16 := by
  obtain ⟨R₀⟩ := Direct20.prepare h hi (W₀.policy h) K P
  obtain ⟨B⟩ := mkList H.rows
  obtain ⟨Z⟩ := L.batch.setup h (B.site R₀) (B.nonePrime R₀) L.off
  obtain ⟨A₀,ha,hp,hc⟩ := L.select N Z W₀ H.ready
  refine ⟨R₀,_,(W₀.policy h).approved A₀,?_⟩
  refine R₀.finish19 hi A₀ (L.N₀ N) L.front (L.N₁ N) (L.N₂ N) (B.stores R₀) ha
    L.injective (fun i _ => L.partners i) hc L.off (B.fronts_due R₀)
    (O := M) H.mean (B.otherHeads R₀ Z hi H.sole) (B.rules R₀) B.before B.after (L.terms Z) ?_ ?_
  · have hb := B.counted R₀
    have hs : ((late X).card : ℝ) = L.primes.card +
        (L.other.card + (L.repeated.card : ℝ) + L.gz.card) := by exact_mod_cast L.counts
    have hv := L.cancelled N Z W₀ A₀ ha hp
    have hw := H.price
    rw [Fintype.card_coe]
    simp only [expect_add_distrib] at hb ⊢
    rw [hs]
    exact addCosts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hw hb
  intro w s b σ c i hi' T e k I hd hn hg hm
  refine H.secure w s b i hi' T e k I hd ?_
  intro j hj p r J hu
  exact B.missed N R₀ Z A₀ hj J hu hn hg hm

end Groups
end
end Tuza.ColorPlan.RegularIndex.Direct22
