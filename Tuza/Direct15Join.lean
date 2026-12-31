import Tuza.Direct15Tally
import Tuza.Direct20Total

/-! # §§14, 17, 20. Duties on the actual P split
A P pair has a modified short permission only against another P
designation or against an ordinary short. At every priority receiver
the original assignment is unchanged. -/
namespace Tuza.ColorPlan.RegularIndex.Direct15.Pair
open Finset Sym2 FullCut Tuza.Requests Draft14 Draft14.Direct20
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}

section Owed
variable (E : Finset (Fin (singleCount F))) (D : Direct20.Policy X) (P : X.Plans) (U : JointDraw V → Supply F)
    (long : Fin (singleCount F) → Edges V → Prop)

def owed (w : JointDraw V) (s : Coin V) (j : Fin (singleCount F)) (T : Edges V) (b : Bool) :=
  (b = true ∧ D.refers P w j T ∧ ¬C.Dispensable (X.entry j) T) ∨
  (OpenTriad G F T ∧ ∃ i ∈ early X, i ≠ j ∧ ¬ Disjoint T (X.entry i) ∧
      release X E long (D.give P U w) i j T b s) ∨
  (¬C.Dispensable (X.entry j) T ∧ ¬∃ i ∈ X.outsideSites, i ∉ late X ∧ i ≠ j ∧
      ∃ e k, C.Incidence (X.entry i) T e k ∧
        (i ∈ team X → ¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F))

def serves (K : C.BlockKit) (w : JointDraw V) (s : Coin V) (Q : X.Orders) (W : C.MarkBuy) :=
  ∀ b σ c, ∀ j ∈ late X, ∀ T e k, C.Incidence (X.entry j) T e k →
    owed E D P U long w s j T b → ¬K.secured b σ c T → Disjoint T (W b σ c) →
    X.ToRegular j T ∧ X.fulfills j T Q b

theorem tag (I : C.Incidence (X.entry i) T e k) (H : owed E D P U long w s i T b) :
    ¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F := by
  rcases H with ⟨_,_,hd⟩|⟨ho,_⟩|⟨hd,_⟩
  · exact .inl hd
  · exact .inr (DraftFamily.outer_key I ho)
  exact .inl hd


theorem owed_iff (ho : i ∉ E) :
    owed E D P U long w s i T b ↔ D.owed P U long w s i T b := by
  simp only [owed,Direct20.Policy.owed,outside X E ho]

end Owed

section Joint
variable {h} {D : Direct20.Policy X} (R : Direct20.Book D h K P)
    {A : Finset C.scarceSites} {B W : C.MarkBuy} {Q O : X.Orders}
    {E : Finset (Fin (singleCount F))}
    {U : JointDraw V → Supply F} {long : Fin (singleCount F) → Edges V → Prop}

set_option maxHeartbeats 1200000 in
include hi in
theorem protects (hE : E ⊆ late X) (hr : R.Route A w B Q) (hc : R.received A w W)
    (hv : serves E D P U long K w s O W) :
    protectsP X K E long (D.give P U w) s (merge X Q O)
      (fun b σ c => B b σ c ∪ W b σ c) := by
  intro b σ c i hm T e k I hd hn hg
  obtain ⟨hb,hW⟩ := disjoint_union_right.mp hg
  rcases mem_union.mp hm with ht|hl
  · have hk : ¬ C.Dispensable (X.entry i) T ∨ k ∉ extended G F :=
      hd.imp (fun H => H.1) (fun H => DraftFamily.outer_key I H.1)
    rcases R.external hi hr hc ht I hk hn hb hW with hx|⟨rfl,j,hj,hjt,hne,hnd,hd',f,r,J⟩
    · exact ⟨hx.1,X.fulfill_lift (B := fun b : Bool => if b then Q else O) true hx.2⟩
    rcases hd with ⟨_,he⟩|⟨_,l,_,hl,hm,ha⟩
    · have hjm : j ∈ mixed X := by_contra fun ho => he ⟨_,hj,ho,hne,_,_,J⟩
      have hja := (mem_union.mp hjm).resolve_left hjt
      have hy := hv true σ c j hja T f r J (.inl ⟨rfl,hd',hnd⟩) hn hW
      exact (X.no_partner_regular h J (X.further_outside (mem_filter.mp ht).1) hne.symm
        (X.incident_meets I) hy.1).elim
    have he := X.other_unique h I hm hl (X.incident_meets J) hne
    subst l
    have hp : X.Near X.mainGroup j T := ⟨i,hne.symm,(in_team X).mp ht,X.incident_meets I⟩
    have he' : i ∉ E := fun hé => (mem_sdiff.mp (hE hé)).2 ht
    rw [outside X E he'] at ha
    simp [assigned,Direct20.Policy.give,hp,selectHead,hd'] at ha
  have hx : owed E D P U long w s i T b := by
    rcases hd with ⟨hnd,hp⟩|ha
    case inr => exact .inr (.inl ha)
    by_cases hh : ∃ j ∈ X.outsideSites, j ∉ late X ∧ j ≠ i ∧ ∃ f r, C.Incidence (X.entry j) T f r ∧
        (j ∈ team X → ¬C.Dispensable (X.entry j) T ∨ r ∉ extended G F)
    case neg => exact .inr (.inr ⟨hnd,hh⟩)
    obtain ⟨j,hj,hjl,hne,f,r,J,hh⟩ := hh
    have hjm : j ∈ mixed X := by_contra fun ho => hp ⟨_,hj,ho,hne,_,_,J⟩
    have hjt := (mem_union.mp hjm).resolve_right hjl
    rcases R.external hi hr hc hjt J (hh hjt) hn hb hW with hy|⟨rfl,l,_,_,hl',_,hr',g,t,Z⟩
    · exact (X.no_partner_regular h J (X.further_outside (mem_filter.mp (late_out X hl)).1)
        hne.symm (X.incident_meets I) hy.1).elim
    have he := X.other_unique h J (X.incident_meets Z) hl' (X.incident_meets I) hne.symm
    exact .inl ⟨rfl,he ▸ hr',hnd⟩
  have hu := hv b σ c i hl T e k I hx hn hW
  exact ⟨hu.1,X.fulfill_lift (B := fun b : Bool => if b then Q else O) false hu.2⟩


end Joint

section Account
variable {h} {D : Direct20.Policy X} (E : Finset (Fin (singleCount F))) (R : Direct20.Book D h K P)
    (A : Finset C.scarceSites)
def remaining (long : Fin (singleCount F) → Edges V → Prop) (d : ℕ) (p : ℝ) :=
  ∃ U : JointDraw V → Supply F, MeanSupply X (early X) U ∧
  ∃ (O : JointDraw V → Coin V → X.Orders) (W : JointDraw V → Coin V → C.MarkBuy)
    (u : JointDraw V → Coin V → C.MarkTally),
    (∀ w s, R.received A w (W w s)) ∧
    (∀ w s, serves E D P U long K w s (O w s) (W w s)) ∧
    (∀ w s, C.MarkBound (W w s) (u w s) d (p * packingNumber G)) ∧
    (𝔼 w, 𝔼 s, (C.tallyWeight (u w s) + X.totalOrders P (O w s))) + D.openPrice A ≤
      86 * (late X).card + 14 * C.release.card + R.fees + 86 * A.card +
        (𝔼 π, C.tallyWeight (R.tally A π))

end Account

variable (E : Finset (Fin (singleCount F)))
include h hi
set_option maxHeartbeats 1000000 in
theorem complete (hE : E ⊆ late X) {d : ℕ} {p : ℝ}
    (H : ∀ long, validLong X long →
      ∃ (D : Direct20.Policy X) (R : Direct20.Book D h K P) (A : Finset C.scarceSites),
        D.permitted A ∧ remaining E R A long d p) :
    countedP X K P E (max 12 d) (2+p) := by
  intro long hl
  obtain ⟨D,R,A,ha,U,hu,O,W,u,hc,hv,hw,hp⟩ := H long hl
  obtain ⟨Z⟩ := R.install hi A ha
  refine ⟨D.give P U,D.give_mean h hi P U hu,fun w s => merge X (Z.orders w) (O w s),
    fun w s b σ c => Z.extra w b σ c ∪ W w s b σ c,fun w s b σ c => Z.u w b σ c + u w s b σ c,
    fun w s => protects hi R hE (Z.route w) (hc w s) (hv w s),?_,?_⟩
  · intro w s
    rw [add_mul]
    exact (R.terms A Z w).union (hw w s)
  have hh (w : JointDraw V) (s : Coin V) :
      C.tallyWeight (fun b σ c => Z.u w b σ c + u w s b σ c) +
        X.totalOrders P (merge X (Z.orders w) (O w s)) ≤
      C.tallyWeight (Z.u w) + X.totalOrders P (Z.orders w) +
        (C.tallyWeight (u w s) + X.totalOrders P (O w s)) := by
    rw [C.tally_add]
    linarith only [merge_cost X P (Z.orders w) (O w s)]
  refine (expect_le_expect (s := univ) fun w _ => expect_le_expect (s := univ)
    fun s _ => hh w s).trans ?_
  have he := Z.price
  rw [expect_add_distrib,expect_add_distrib,mean_first (fun π => C.tallyWeight (R.tally A π))] at he
  simp_rw [expect_add_distrib,Fintype.expect_const] at hp ⊢
  linarith only [hp,he]

end
end Tuza.ColorPlan.RegularIndex.Direct15.Pair

