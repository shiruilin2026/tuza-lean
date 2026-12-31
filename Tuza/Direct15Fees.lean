import Tuza.Direct15Gate

/-! # Section 15. Per-contact K prepayments and regular orders at U₂ -/
namespace Tuza.ColorPlan.RegularIndex.Direct15
open Finset Sym2 FullCut Tuza.Requests Tuza.Tickets
open Tuza.Credits (bit)
open Tuza.Credits.Priority
open scoped BigOperators Classical
noncomputable section
universe v j
variable {V : Type v} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T R W : Edges V} {i : PageGroup (Sym2 V)}
    {e f g k r s t a b p q d l m n r' a' d' : Sym2 V}
    {u v w x y z : V}
    (h : IsOptimal (triangles G) F) (hi : C.DistinctInputs)
    {D : Finset (Edges V)} (L : C.KLabels D)
    (M : ShortGrouping D L.red L.spoke) (prepaid : Finset (Edges V))
    (X : C.RegularIndex) (P : X.Plans)
    (hd : ∀ T ∈ D, ∀ z, T ≠ X.single z)
    (A : C.Giant S f e m a r i) (U : C.SideBase S f p q d l) (hl : l ∉ extended G F)

variable {o : Fin (singleCount F)} (inbox : Finset (Edges V)) (allow : Allow V)

/-- A slot has a full paid permission exactly at a regular contact or
an eligible K prepayment. -/
def paid2 (o : Fin (singleCount F)) (f : Sym2 V) (W T : Edges V) : Bool :=
  decide (X.ToRegular o T ∨ W ∈ L.ask M ∅ (X.entry o) f)

def permit2 (T : Edges V) (f g : Sym2 V) (paid : Bool) (z : Draw2 V) : Prop :=
  if paid then True else if T ∈ inbox then allow T (z.2 T) else key z.1 f < key z.1 g

theorem permission2 (hf : Fair inbox allow) (hne : f ≠ g) (paid : Bool) :
    Gate T f g (permit2 inbox allow T f g paid) paid := by
  unfold permit2
  cases paid
  · by_cases he : T ∈ inbox
    · simp only [he,Bool.false_eq_true,↓reduceIte]
      exact .localTest _ (hf _ he)
    simp only [he,Bool.false_eq_true,↓reduceIte]
    exact .orderTest hne
  simp only [↓reduceIte]
  exact .localTest (fun _ => True) (by simp [grantFloor])

theorem reasonableK (W : Edges V) : C.priceK W (L.long W) (L.short W) ≤ 5 ∧
    0 ≤ C.priceK W (L.long W) (L.short W) := by
  unfold priceK
  split <;> norm_num

def payment2 (o : Fin (singleCount F)) (f : Sym2 V) (W : Edges V) :=
  if W ∈ L.ask M ∅ (X.entry o) f then C.priceK W (L.long W) (L.short W) else 0

include h in
theorem regular_partner (J : C.PriorityJoin (X.entry o) W f p s)
    (hr : X.ToRegular o {f,p,s}) : ∃ z, W = X.single z := by
  obtain ⟨z,g,k,l,H,he⟩ := hr
  have hp : p ∈ ({g,k,l} : Edges V) := by rw [←he]; simp
  rw [mem_insert,mem_insert,mem_singleton] at hp
  have hn : p ≠ k := fun hh => disjoint_left.mp (J.separate h.feasible) H.right (hh ▸ J.second)
  have hn' : p ≠ l := fun hh =>
    C.red_out h.feasible H.red (hh ▸ (mem_sdiff.mp (C.single_edge_blue h.feasible J.right J.second)).1)
  obtain rfl := hp.resolve_right (fun hh => hh.elim hn hn')
  exact ⟨z,singleton_injective (h.feasible.owner J.right H.first
    (by simpa using J.second : p ∈ support {W}) (by simpa using H.left))⟩

include h hd in
theorem payment2_bound (J : C.PriorityJoin (X.entry o) W f p s) :
    X.designationFee o {f,p,s} false + payment2 L M X o f W ≤
      grantFee (paid2 L M X o f W {f,p,s}) := by
  by_cases hr : X.ToRegular o {f,p,s}
  · obtain ⟨z,hz⟩ := regular_partner h X J hr
    have hn : W ∉ L.ask M ∅ (X.entry o) f :=
      fun ha => hd _ (L.ask_sub M ∅ ha) z hz
    norm_num [payment2,paid2,grantFee,designationFee,hr,hn]
  by_cases hm : W ∈ L.ask M ∅ (X.entry o) f
  · simpa [payment2,paid2,grantFee,designationFee,hr,hm] using (reasonableK L W).1
  simp [payment2,paid2,grantFee,designationFee,hr,hm]

include h in
theorem payment2_sum (J : C.PriorityJoin (X.entry o) W f p s)
    (H : C.PriorityJoin (X.entry o) R f q t) (hn : p ≠ q)
    (hl : C.basicTriangles f = {{f,p,s},{f,q,t}}) :
    L.pay M ∅ (X.entry o) f = payment2 L M X o f W + payment2 L M X o f R := by
  have hwr : W ≠ R := by
    rintro rfl
    exact hn (J.fixed_contact h H).1
  let A := L.ask M ∅ (X.entry o) f
  have hp : A ⊆ {W,R} := by
    intro U hu
    obtain ⟨k,B,_⟩ := (mem_filter.mp hu).2
    have he := (B.incidence h.feasible).basic (B.basic h.feasible)
    rw [hl,mem_insert,mem_singleton] at he
    rw [mem_insert,mem_singleton]
    rcases he with hh|hh
    · have hL := (X.join_owner h B.flip J.flip
        ((insert_comm _ _ _).trans (hh.trans (insert_comm _ _ _)))).1
      exact .inl hL
    exact .inr (X.join_owner h B.flip H.flip
      ((insert_comm _ _ _).trans (hh.trans (insert_comm _ _ _)))).1
  unfold KLabels.pay payment2
  have hh : ({W,R} : Finset _).filter (· ∈ A) = L.ask M ∅ (X.entry o) f := by
    ext Y
    exact mem_filter.trans ⟨And.right,fun hy => ⟨hp hy,hy⟩⟩
  conv_lhs => rw [←hh,sum_filter,sum_insert (by simpa using hwr),sum_singleton]

include h hi hd in
theorem pair_order (J : C.PriorityJoin (X.entry o) W f p s)
    (H : C.PriorityJoin (X.entry o) R f q t) (hn : p ≠ q)
    (hl : C.basicTriangles f = {{f,p,s},{f,q,t}}) :
    ∃ Q, X.totalOrders P Q + (L.pay M ∅ (X.entry o) f : ℝ) ≤
          ((grantFee (paid2 L M X o f W {f,p,s}) +
            grantFee (paid2 L M X o f R {f,q,t}) : ℚ) : ℝ) ∧
      X.fulfills o {f,p,s} Q true ∧ X.fulfills o {f,q,t} Q true := by
  obtain ⟨Q,hq,h₁,h₂⟩ := X.route_pair h hi P o {f,p,s} {f,q,t} false false
  refine ⟨Q,?_,h₁ true (.inr rfl),h₂ true (.inr rfl)⟩
  rw [payment2_sum h L M X J H hn hl]
  refine (add_le_add_left hq _).trans ?_
  rw [← Rat.cast_add]
  exact (Rat.cast_le (K := ℝ)).mpr (by
    linarith only [payment2_bound h L M X hd J,payment2_bound h L M X hd H])

/-- Heads protection can be released only to the named regular order,
the named K recipient, the successful local request or a priority win.
The all-marked issued contact is excluded in every case. -/
def out2 (o : Fin (singleCount F)) (f r : Sym2 V) (Q : X.Orders)
    (z : Draw2 V) (T : Edges V) : Prop :=
  T ∈ C.basicTriangles f ∧
    (r ∈ T → ¬ C.MarkedAdditions (X.entry o) f) ∧
    ((X.ToRegular o T ∧ X.fulfills o T Q true) ∨
      (¬X.ToRegular o T ∧ ∃ j ∈ X.outsideSites, j ≠ o ∧ ∃ g t,
        C.PriorityJoin (X.entry o) (X.entry j) f g t ∧ T = {f,g,t} ∧
          (X.entry j ∈ L.ask M ∅ (X.entry o) f ∨
          (T ∈ inbox ∧ allow T (z.2 T)) ∨ (T ∉ inbox ∧ key z.1 f < key z.1 g))))

include h in
theorem outgoing2 (J : C.PriorityJoin (X.entry o) W f p s)
    (hr : r ∉ extended G F) (hopen : r = s → ¬C.MarkedAdditions (X.entry o) f)
    {Q : X.Orders} (hq : X.fulfills o {f,p,s} Q true)
    (z : Draw2 V) (hz : permit2 inbox allow {f,p,s} f p (paid2 L M X o f W {f,p,s}) z) :
    out2 L M X inbox allow o f r Q z {f,p,s} := by
  refine ⟨(J.incidence h.feasible).basic (J.basic h.feasible),?_,?_⟩
  · intro ht
    rw [mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|he
    · exact (hr (mem_union_left _ (IsFeasible.single_sub J.left J.first))).elim
    · exact (hr (mem_union_left _ (IsFeasible.single_sub J.right J.second))).elim
    exact hopen he
  by_cases hreg : X.ToRegular o {f,p,s}
  · exact .inl ⟨hreg,hq⟩
  obtain ⟨j,rfl⟩ := (X.mem W).mp J.right
  refine .inr ⟨hreg,j,mem_sdiff.mpr ⟨mem_univ _,fun hR =>
    hreg ⟨⟨j,hR⟩,_,_,_,(J.common h.feasible).swap,insert_comm _ _ _⟩⟩,
    fun he => (J.common h.feasible).ne (congrArg X.entry he.symm),_,_,J,rfl,?_⟩
  by_cases ha : X.entry j ∈ L.ask M ∅ (X.entry o) f
  · exact .inl ha
  simp only [permit2,paid2,hreg,ha,or_self,decide_false,Bool.false_eq_true,↓reduceIte] at hz
  split at hz
  · exact .inr (.inl ⟨by assumption,hz⟩)
  exact .inr (.inr ⟨by assumption,hz⟩)
end
end Tuza.ColorPlan.RegularIndex.Direct15
