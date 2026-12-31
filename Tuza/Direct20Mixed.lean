import Tuza.Direct20Team
import Tuza.Draft21Bills

/-! ## Sections 14, 20 and 22. Complementary duties at the priority boundary

The long M permission uses precisely the orders not delegated to M.
On tails a basic contact is retained even at a dispensable incidence.
A dispensable marked contact instead leaves the opposite buyer liable.
Only actual referrals, ordinary assignments and contacts without another
payer are sent to the later rows. -/
namespace Tuza.ColorPlan.RegularIndex.Draft14.Direct20
open Finset Sym2 FullCut Tuza.Requests
open Credits (bit)
open Credits.Priority (key wins_pair)
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {X : C.RegularIndex}
    {K : C.BlockKit} {P : X.Plans}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {S T W Z : Edges V} {e f g p r k t : Sym2 V} {i j : Fin (singleCount F)}
    {σ : C.B → Fin 3} {c : V → Bool} {b : Bool} {w : JointDraw V} {s : Coin V}


namespace Policy
variable (D : Policy X) (P : X.Plans) (U : JointDraw V → Supply F)
    (long : Fin (singleCount F) → Edges V → Prop)

def give (w : JointDraw V) : Supply F := fun i T =>
  if X.Near X.mainGroup i T then selectHead _ (fun v => ¬D.refers P v i T) w else U w i T

include h hi in
theorem give_mean (hu : MeanSupply X (early X) U) :
    MeanSupply X (early X) (D.give P U) := by
  intro i hm hp e A T ht hn h₁ h₂
  by_cases hT : X.Near X.mainGroup i T
  · simp only [give,ite_eq_left hT]
    rw [selection_units]
    have ho := X.safe_draw h D.L (early_out X hm) A ht
    unfold OpenHalf at ho
    have hm : (1 : ℚ)/2 ≤ 𝔼 w, bit (¬D.refers P w i T) := by
      refine ho.trans (expect_le_expect fun w _ => ?_)
      by_cases hh : D.refers P w i T
      · simp [bit,hh,D.delegates h hi hh]
      simp [bit,hh]
      split <;> norm_num
    linarith only [hm]
  simp only [give,ite_eq_right hT]
  exact hu i hm hp e A T ht hn h₁ h₂

def owed (w : JointDraw V) (s : Coin V) (j : Fin (singleCount F)) (T : Edges V) (b : Bool) :=
  (b = true ∧ D.refers P w j T ∧ ¬C.Dispensable (X.entry j) T) ∨
  (OpenTriad G F T ∧ ∃ i ∈ early X, i ≠ j ∧ ¬ Disjoint T (X.entry i) ∧
      assigned X long (D.give P U w) i T b s) ∨
  (¬C.Dispensable (X.entry j) T ∧ ¬∃ i ∈ X.outsideSites, i ∉ late X ∧ i ≠ j ∧
      ∃ e k, C.Incidence (X.entry i) T e k ∧
        (i ∈ team X → ¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F))

def serves (K : C.BlockKit) (w : JointDraw V) (s : Coin V) (Q : X.Orders) (W : C.MarkBuy) :=
  ∀ b σ c, ∀ j ∈ late X, ∀ T e k, C.Incidence (X.entry j) T e k →
    D.owed P U long w s j T b → ¬K.secured b σ c T → Disjoint T (W b σ c) →
    X.ToRegular j T ∧ X.fulfills j T Q b

theorem tag (I : C.Incidence (X.entry i) T e k) (H : D.owed P U long w s i T b) :
    ¬C.Dispensable (X.entry i) T ∨ k ∉ extended G F := by
  rcases H with ⟨_,_,hd⟩|⟨ho,_⟩|⟨hd,_⟩
  · exact .inl hd
  · exact .inr (DraftFamily.outer_key I ho)
  exact .inl hd

end Policy

include h in
theorem basic_of_disp (I : C.Incidence (X.entry i) T e k)
    (hd : C.Dispensable (X.entry i) T) (hk : k ∉ extended G F) : C.BasicKey e k := by
  obtain ⟨j,_,f,r,W,rfl,_⟩ := X.opposite_site h I hd.1
  obtain rfl := C.exterior_tag (I.key_of_red h.feasible (by simp : r ∈ _) W.red) hk
  exact ⟨hk,f,C.single_nonbase h.feasible W.second W.right,W.triad⟩

namespace Book
variable {h} {D : Policy X} (R : Book D h K P)
    {A : Finset C.scarceSites} {B W : C.MarkBuy} {Q O : X.Orders}

def received (A : Finset C.scarceSites) (w : JointDraw V) (W : C.MarkBuy) :=
  ∀ b σ c T, ¬K.secured b σ c T → Disjoint T (W b σ c) →
    Disjoint T (R.buy A w.1 b σ c) ∧ (∀ i, ¬(R.tickets i).Due T b c) ∧ D.exceptions A b T

include hi in
theorem external (hr : R.Route A w B Q) (hc : R.received A w W)
    (hm : i ∈ team X) (I : C.Incidence (X.entry i) T e k)
    (hd : ¬ C.Dispensable (X.entry i) T ∨ k ∉ extended G F)
    (hn : ¬K.secured b σ c T) (hb : Disjoint T (B b σ c)) (hg : Disjoint T (W b σ c)) :
    (X.ToRegular i T ∧ X.fulfills i T Q b) ∨
    (b = true ∧ ∃ j ∈ X.outsideSites, j ∉ team X ∧ j ≠ i ∧ ¬C.Dispensable (X.entry j) T ∧
      D.refers P w j T ∧ ∃ f r, C.Incidence (X.entry j) T f r) := by
  have hp : ¬ C.Dispensable (X.entry i) T ∨ C.BasicKey e k :=
    or_iff_not_imp_left.mpr fun hh => basic_of_disp h I (not_not.mp hh) (hd.resolve_left hh)
  obtain ⟨ha,hl,hx⟩ := hc b σ c T hn hg
  obtain ⟨rfl,U,f,r,J,rfl,hm',hout,hnd,hq⟩ :=
    R.outward hi hr ((in_team X).mp hm) I hp hn hb ha hl hx
  obtain ⟨j,rfl⟩ := (X.mem _).mp J.right
  by_cases hj : j ∈ X.sites
  · let z : X.sites := ⟨j,hj⟩
    have ht : X.Target i {e,f,r} z f e r :=
      ⟨J.flip.common h.feasible,insert_comm _ _ _⟩
    refine .inl ⟨⟨z,_,_,_,ht⟩,?_⟩
    intro z' a d t ht' v
    obtain ⟨rfl,rfl,rfl,rfl⟩ := X.targets_unique h hi ht ht'
    exact hq _ rfl v
  have ho : j ∉ team X := mt (in_team X).mp hout
  exact .inr ⟨rfl,j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,ho,ne_of_mem_of_not_mem hm ho |>.symm,
    hnd,⟨_,(in_team X).mp hm,_,_,_,J,rfl,hm'⟩,_,_,partner J h.feasible⟩

variable {U : JointDraw V → Supply F} {long : Fin (singleCount F) → Edges V → Prop}

set_option maxHeartbeats 1200000 in
include hi in
theorem protects (hr : R.Route A w B Q) (hc : R.received A w W)
    (hv : D.serves P U long K w s O W) :
    Draft14.protects X K long (D.give P U w) s (merge X Q O)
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
    simp [assigned,Policy.give,hp,selectHead,hd'] at ha
  have hx : D.owed P U long w s i T b := by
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

end Book
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
