import Tuza.Cut
import Tuza.Hall
import Mathlib.Tactic.FinCases

/-!
# The fair-coin full cut of §3

The geometric and exchange hypotheses are explicit in `Plan`. In fact
the fair common coin permits a simpler payment for a chosen block class.
On tails, buy both of its crossing demands even if the red edge was
also bought. On heads every noncrossing block edge is already paid.
This still costs at most half a unit on average per class.
-/

namespace Tuza.FullCut
open Finset Sym2
open scoped BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {s a k D : ℕ}

abbrev Edges (V : Type*) := Finset (Sym2 V)
abbrev Rule (V : Type*) := (V → Bool) → Edges V

/-- The budget is in half-edge units. -/
def Paid (p : Rule V) (n : ℕ) : Prop :=
  2 * (𝔼 x, ((p x).card : ℚ)) ≤ n

variable {p q : Rule V} {n m : ℕ}

lemma Paid.mono (h : Paid p n) (hn : n ≤ m) : Paid p m :=
  le_trans h (Nat.cast_le.mpr hn)

lemma Paid.union (h : Paid p n) (g : Paid q m) :
    Paid (fun x => p x ∪ q x) (n + m) := by
  have hh : (𝔼 x, ((p x ∪ q x).card : ℚ)) ≤
      𝔼 x, (((p x).card : ℚ) + (q x).card) :=
    expect_le_expect fun x _ => by exact_mod_cast card_union_le (p x) (q x)
  rw [expect_add_distrib] at hh
  unfold Paid at *
  rw [Nat.cast_add]
  linarith

lemma Paid.many {ι : Type*} (S : Finset ι) (p : ι → Rule V) (c : ι → ℕ)
    (h : ∀ i ∈ S, Paid (p i) (c i)) :
    Paid (fun x => S.biUnion fun i => p i x) (∑ i ∈ S, c i) := by
  have hh : (𝔼 x, ((S.biUnion fun i => p i x).card : ℚ)) ≤
      𝔼 x, ∑ i ∈ S, ((p i x).card : ℚ) := by
    apply expect_le_expect
    intro x _
    exact_mod_cast (card_biUnion_le (s := S) (t := fun i => p i x))
  rw [expect_sum_comm] at hh
  unfold Paid
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℚ) ≤ 2)).trans
  rw [mul_sum, Nat.cast_sum]
  exact sum_le_sum h

lemma paid_point {p : Rule V} {c : ℕ} (h : ∀ x, (p x).card ≤ c) : Paid p (2*c) := by
  unfold Paid
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun x _ => Nat.cast_le.mpr (h x))
    (by norm_num)

lemma paid_select (G : SimpleGraph V) (S : Edges V) (b : Bool) :
    Paid (fun x => Cut.select G x S b) S.card := by
  unfold Paid
  rw [Cut.select_mean]
  have hc : ((Cut.prune G S).card : ℚ) ≤ S.card := Nat.cast_le.mpr (Cut.prune_card _ _)
  linarith

omit [DecidableEq V] [Fintype V] in
lemma paid_mem {S : Edges V} {x : V → Bool} {e : Sym2 V} {b : Bool}
    (he : e ∈ G.edgeSet) (hs : e ∈ S) (hx : Cut.same x e = b) :
    e ∈ Cut.select G x S b := mem_filter.mpr ⟨Cut.mem_prune.mpr ⟨hs,he⟩,hx⟩

structure Block (V : Type*) where
  u : V
  v : V
  w : V
  z : V
  inputs : Edges V

namespace Block

variable (K : Block V)

def edges : Edges V :=
  {s(K.u,K.v),s(K.u,K.w),s(K.u,K.z),s(K.v,K.w),s(K.v,K.z),s(K.w,K.z)}

def face (T : Edges V) : Prop :=
  T = tri K.u K.v K.w ∨ T = tri K.u K.v K.z ∨
    T = tri K.u K.w K.z ∨ T = tri K.v K.w K.z

def opposite (r : Fin 3) : Edges V :=
  if r = 0 then {s(K.u,K.v),s(K.w,K.z)}
  else if r = 1 then {s(K.u,K.w),s(K.v,K.z)}
  else {s(K.u,K.z),s(K.v,K.w)}

omit [Fintype V] in
lemma face_sub {T : Edges V} (h : K.face T) : T ⊆ K.edges := by
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [edges,tri,insert_subset_iff,Sym2.eq_swap (a := K.z),
      Sym2.eq_swap (a := K.w) (b := K.u)]

omit [Fintype V] in
lemma opposite_hits {T : Edges V} (h : K.face T) (r : Fin 3) :
    ∃ e ∈ T, e ∈ K.opposite r := by
  fin_cases r <;> rcases h with rfl|rfl|rfl|rfl <;>
    simp [opposite,tri,Sym2.eq_swap (a := K.z),
      Sym2.eq_swap (a := K.w) (b := K.u)]

omit [Fintype V] in
lemma edges_card : K.edges.card ≤ 6 := by
  unfold edges
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))))))

def allEdges (b : Bool) : Prop := b = true ∨ K.inputs.Nonempty

def buy (G : SimpleGraph V) (b : Bool) (r : Fin 3) (x : V → Bool) : Edges V := by
  classical
  let N := Cut.select G x K.edges true
  exact if K.allEdges b ∨ N.card = 2 then N else K.opposite r

def price (b : Bool) : ℕ := by
  classical
  exact if K.allEdges b then 6 else 4

lemma pays (G : SimpleGraph V) (b : Bool) (r : Fin 3) :
    Paid (K.buy G b r) (K.price b) := by
  classical
  by_cases h : K.allEdges b
  · have he : K.buy G b r = fun x => Cut.select G x K.edges true := by
      funext x
      simp [buy,h]
    rw [he,price,ite_eq_left h]
    exact (paid_select G K.edges true).mono K.edges_card
  · rw [price, ite_eq_right h]
    apply paid_point (c := 2)
    intro x
    simp only [buy,h,false_or]
    split
    · exact le_of_eq (by assumption)
    · unfold opposite
      split_ifs <;> exact card_le_two

lemma covers {T : Edges V} (h : K.face T) (ht : T ∈ triangles G)
    (b : Bool) (r : Fin 3) (x : V → Bool) : ∃ e ∈ T, e ∈ K.buy G b r x := by
  simp only [buy]
  split
  · obtain ⟨e,he,hx⟩ := Cut.noncrossing ht x
    exact ⟨e,he,paid_mem (triangle_subset_edges G ht he) (K.face_sub h he) hx⟩
  · exact K.opposite_hits h r

omit [Fintype V] in
lemma buy_mem {e : Sym2 V} {x : V → Bool} {b : Bool} (r : Fin 3)
    (h : K.allEdges b) (hg : e ∈ G.edgeSet) (he : e ∈ K.edges) (hx : Cut.same x e = true) :
    e ∈ K.buy G b r x := by
  simpa [buy,h] using paid_mem hg he hx

omit [Fintype V] in
lemma price_sum : K.price true + K.price false + (if K.inputs = ∅ then 2 else 0) = 12 := by
  classical
  by_cases h : K.inputs = ∅ <;> simp [price, allEdges, nonempty_iff_ne_empty, h]

end Block

/-- Each class is keyed by an edge. A key represents an exterior edge
unless it designates one of the blocks. The incidence graph has already
discarded dispensable incidences. -/
structure Single (V : Type*) (k : ℕ) where
  demands : Edges V
  rel : Sym2 V → Sym2 V → Prop
  kind : Sym2 V → Option (Fin k)
  three : demands.card = 3
  unmatched : ¬∃ f : demands → Sym2 V, Function.Injective f ∧ ∀ i, rel i.val (f i)
  two : ∀ q j, kind q = some j →
    ∃ S : Edges V, S.card ≤ 2 ∧ ∀ e ∈ demands, rel e q → e ∈ S

namespace Single
variable (S : Single V k)

structure Choices (S : Single V k) where
  left : Edges V
  right : Edges V
  size : left.card + right.card ≤ 2
  hit : ∀ e ∈ S.demands, ∀ q, S.rel e q → e ∈ left ∨ q ∈ right

def choose : S.Choices := by
  apply Classical.choice
  obtain ⟨l,r,hc,_,_,hh⟩ := two_choices S.three S.rel S.unmatched
  exact ⟨⟨l,r,hc,hh⟩⟩

def requests (q : Sym2 V) : Edges V := by
  classical
  exact S.demands.filter fun e => S.rel e q

omit [Fintype V] [DecidableEq V] in
lemma mem_requests {q e : Sym2 V} : e ∈ S.requests q ↔ e ∈ S.demands ∧ S.rel e q := by
  classical
  simp [requests]

def rightPay (G : SimpleGraph V) (b : Bool) (q : Sym2 V) : Rule V :=
  match S.kind q with
  | none => fun x => Cut.select G x {q} true
  | some _ => if b then fun _ => ∅ else fun x => Cut.select G x (S.requests q) false

def rightPrice (b : Bool) (q : Sym2 V) : ℕ :=
  match S.kind q with
  | none => 1
  | some _ => if b then 0 else 2

lemma pays_right (G : SimpleGraph V) (b : Bool) (q : Sym2 V) :
    Paid (S.rightPay G b q) (S.rightPrice b q) := by
  unfold rightPay rightPrice
  cases h : S.kind q with
  | none => exact (paid_select G {q} true).mono (by simp)
  | some j =>
    obtain ⟨T,ht,hs⟩ := S.two q j h
    cases b
    · exact (paid_select G (S.requests q) false).mono ((card_le_card
        (show S.requests q ⊆ T from fun e he =>
          hs e ((S.mem_requests).mp he).1 ((S.mem_requests).mp he).2)).trans ht)
    · exact paid_point (c := 0) fun _ => by simp

def buy (G : SimpleGraph V) (b : Bool) (x : V → Bool) :=
  Cut.select G x S.choose.left false ∪ S.choose.right.biUnion fun q => S.rightPay G b q x

def price (b : Bool) := S.choose.left.card + ∑ q ∈ S.choose.right, S.rightPrice b q

lemma pays (G : SimpleGraph V) (b : Bool) : Paid (S.buy G b) (S.price b) :=
  (paid_select G S.choose.left false).union
    (Paid.many S.choose.right _ _ (fun q _ => S.pays_right G b q))

omit [DecidableEq V] in
lemma total : S.price true + S.price false ≤ 4 := by
  have he : ∀ q, S.rightPrice true q + S.rightPrice false q = 2 := by
    intro q
    unfold rightPrice
    cases S.kind q <;> rfl
  have hs := sum_congr (s₁ := S.choose.right) rfl (fun q _ => he q)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hs
  unfold price
  have := S.choose.size
  omega

end Single

/-- The inputs needed from the structural argument. Here `a` counts
ordinary books, and `k` counts blocks. The ordinary list excludes the
compulsory bases. The two size conditions express the count of released
bases and the normalized count of distinct closings. -/
structure Plan (G : SimpleGraph V) (s a k D : ℕ) where
  compulsory : Edges V
  ordinary : Edges V
  blocks : Fin k → Block V
  singles : Fin s → Single V k
  releases : ℕ
  inputs_mem : ∀ j, (blocks j).inputs ⊆ (blocks j).edges
  count : 2 * compulsory.card + ordinary.card + releases ≤ 3*s + 6*a
  normalized : D ≤ releases + (∑ j, if (blocks j).inputs = ∅ then 1 else 0)
  pattern : ∀ T ∈ triangles G,
    ¬Disjoint T compulsory ∨
    (∃ j, (blocks j).face T) ∨
    T ⊆ ordinary ∪ univ.biUnion (fun j => (blocks j).inputs) ∨
    ∃ i e f r q, e ∈ (singles i).demands ∧ (singles i).rel e q ∧
      e ∈ ordinary ∧ f ∈ ordinary ∧ T = {e,f,r} ∧
      (match (singles i).kind q with
       | none => r = q
       | some j => r ∈ (blocks j).edges)

namespace Plan
variable (P : Plan G s a k D)

/-- The same coin is shared by all blocks. The conclusions hold for
every fixed vector of opposite-pair choices. -/
def buy (b : Bool) (r : Fin k → Fin 3) (x : V → Bool) : Edges V :=
  (P.compulsory ∪ Cut.select G x P.ordinary true) ∪
    (univ.biUnion fun j => (P.blocks j).buy G b (r j) x) ∪
    (univ.biUnion fun i => (P.singles i).buy G b x)

def price (b : Bool) : ℕ :=
  2 * P.compulsory.card + P.ordinary.card +
    (∑ j, (P.blocks j).price b) + (∑ i, (P.singles i).price b)

lemma pays (b : Bool) (r : Fin k → Fin 3) : Paid (P.buy b r) (P.price b) := by
  have hc : Paid (fun _ => P.compulsory) (2 * P.compulsory.card) :=
    paid_point fun _ => le_rfl
  exact ((hc.union (paid_select G P.ordinary true)).union
    (Paid.many univ _ _ (fun j _ => (P.blocks j).pays G b (r j)))).union
    (Paid.many univ _ _ (fun i _ => (P.singles i).pays G b))

lemma covers (b : Bool) (r : Fin k → Fin 3) (x : V → Bool) :
    IsCover (triangles G) (P.buy b r x) := by
  intro T ht
  have ho {e : Sym2 V} (he : e ∈ T) (h : e ∈ P.ordinary) (hx : Cut.same x e = true) :
      e ∈ P.buy b r x := mem_union_left _ (mem_union_left _ (mem_union_right _
        (paid_mem (triangle_subset_edges G ht he) h hx)))
  have hblock (j : Fin k) {e : Sym2 V} (he : e ∈ (P.blocks j).buy G b (r j) x) :
      e ∈ P.buy b r x := mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨j,mem_univ _,he⟩))
  have hsingle (i : Fin s) {e : Sym2 V} (he : e ∈ (P.singles i).buy G b x) :
      e ∈ P.buy b r x := mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
  obtain ⟨u,hu,hx⟩ := Cut.noncrossing ht x
  rcases P.pattern T ht with hc|⟨j,hj⟩|hs|⟨i,e,f,z,q,hed,hrel,he,hf,heq,hq⟩
  · obtain ⟨e,he,ha⟩ := not_disjoint_iff.mp hc
    exact ⟨e,he,mem_union_left _ (mem_union_left _ (mem_union_left _ ha))⟩
  · obtain ⟨e,he,hb⟩ := (P.blocks j).covers hj ht b (r j) x
    exact ⟨e,he,hblock j hb⟩
  · refine ⟨u,hu,?_⟩
    rcases mem_union.mp (hs hu) with ho' | hb
    · exact ho hu ho' hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact hblock j ((P.blocks j).buy_mem _ (Or.inr ⟨u,hj⟩)
      (triangle_subset_edges G ht hu) (P.inputs_mem j hj) hx)
  · have het : e ∈ T := by simp [heq]
    have hft : f ∈ T := by simp [heq]
    cases hxe : Cut.same x e with
    | true => exact ⟨e,het,ho het he hxe⟩
    | false =>
      cases hxf : Cut.same x f with
      | true => exact ⟨f,hft,ho hft hf hxf⟩
      | false =>
        have huz : u = z := by
          simp only [heq, mem_insert, mem_singleton] at hu
          rcases hu with rfl|rfl|h
          · simp [hxe] at hx
          · simp [hxf] at hx
          · exact h
        subst u
        rcases (P.singles i).choose.hit e hed q hrel with hl|hr
        · exact ⟨e,het,hsingle i (mem_union_left _
            (paid_mem (triangle_subset_edges G ht het) hl hxe))⟩
        have hright {w : Sym2 V} (hw : w ∈ (P.singles i).rightPay G b q x) :
            w ∈ P.buy b r x :=
          hsingle i (mem_union_right _ (mem_biUnion.mpr ⟨q,hr,hw⟩))
        cases hk : (P.singles i).kind q with
        | none =>
          simp only [hk] at hq
          refine ⟨z,hu,hright ?_⟩
          simp only [Single.rightPay,hk]
          exact paid_mem (triangle_subset_edges G ht hu) (mem_singleton.mpr hq) hx
        | some j =>
          simp only [hk] at hq
          cases b with
          | true => exact ⟨z,hu,hblock j ((P.blocks j).buy_mem _ (.inl rfl)
              (triangle_subset_edges G ht hu) hq hx)⟩
          | false =>
            refine ⟨e,het,hright ?_⟩
            simp only [Single.rightPay,hk,Bool.false_eq_true,ite_false]
            exact paid_mem (triangle_subset_edges G ht het)
              ((P.singles i).mem_requests.mpr ⟨hed,hrel⟩) hxe

lemma price_sum : P.price true + P.price false + 2*D ≤ 10*s + 12*(a+k) := by
  have hs := sum_le_sum (s := univ) (fun i _ => (P.singles i).total)
  have hb := sum_congr (s₁ := univ) rfl (fun j _ => (P.blocks j).price_sum)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs hb
  have he : (∑ j, if (P.blocks j).inputs = ∅ then 2 else 0) =
      2 * ∑ j, if (P.blocks j).inputs = ∅ then 1 else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp
  rw [he] at hb
  have := P.count
  have := P.normalized
  unfold price
  omega

/-- Uniform independent choices of one opposite pair per block, one
shared fair coin, and the uniform independent vertex bits. -/
def meanCost : ℚ :=
  𝔼 r : Fin k → Fin 3, 𝔼 b : Bool, 𝔼 x : V → Bool, ((P.buy b r x).card : ℚ)

lemma lower : (coveringNumber G : ℚ) ≤ P.meanCost := by
  apply le_expect univ_nonempty
  intro r _
  apply le_expect univ_nonempty
  intro b _
  exact le_expect univ_nonempty fun x _ => Nat.cast_le.mpr (P.covers b r x).tau_le

lemma upper : P.meanCost ≤ (5/2 : ℚ)*s + 3*((a : ℚ)+k) - (D : ℚ)/2 := by
  apply expect_le univ_nonempty
  intro r _
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
  have hh := P.pays true r
  have ht := P.pays false r
  unfold Paid at hh ht
  have hs := (Nat.cast_le (α := ℚ)).mpr P.price_sum
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs
  linarith only [hh,ht,hs]

include P in
/-- Equation (price) in the manuscript. -/
theorem fair_cut : 2 * coveringNumber G + D ≤ 5*s + 6*(a+k) := by
  have h : 2 * (coveringNumber G : ℚ) + D ≤ 5 * (s : ℚ) + 6 * ((a : ℚ) + k) := by
    linarith only [P.lower,P.upper]
  exact_mod_cast h

end Plan

/-- The sufficient trigger used for each possible payment in an inputless
block class has probability one quarter. It needs no independence between
the two possible payments. -/
lemma class_probability {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (𝔼 b : Bool, 𝔼 x : V → Bool,
      if b = false ∧ Cut.same x e = false then (1 : ℚ) else 0) = 1/4 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  simp only [Bool.true_eq_false, false_and, ite_false, expect_const_zero, true_and, zero_add]
  rw [Cut.edge_half he]
  norm_num

/-- The exact all-edges price of a genuine six-edge block. -/
lemma Block.all_mean (K : Block V) (hc : K.edges.card = 6)
    (hg : (K.edges : Set (Sym2 V)) ⊆ G.edgeSet) {b : Bool} (hb : K.allEdges b) (r : Fin 3) :
    (𝔼 x, ((K.buy G b r x).card : ℚ)) = 3 := by
  have he : K.buy G b r = fun x => Cut.select G x K.edges true := by
    funext x
    simp [Block.buy,hb]
  have hp : Cut.prune G K.edges = K.edges := by
    ext e
    exact Cut.mem_prune.trans ⟨And.left, fun he => ⟨he, hg he⟩⟩
  rw [he, Cut.select_mean, hp, hc]
  norm_num

/-- For an inputless block the matching contains two edges on tails,
including when the split is balanced. -/
lemma Block.inputless_mean (K : Block V) (hc : K.edges.card = 6)
    (hg : (K.edges : Set (Sym2 V)) ⊆ G.edgeSet) (hi : K.inputs = ∅)
    (r : Fin 3) (hr : (K.opposite r).card = 2) :
    (𝔼 b : Bool, 𝔼 x, ((K.buy G b r x).card : ℚ)) = 5/2 := by
  have ht (x : V → Bool) : ((K.buy G false r x).card : ℚ) = 2 := by
    have hf : ¬ K.allEdges false := by simp [Block.allEdges, hi]
    simp only [Block.buy,hf,false_or]
    split
    · next h => rw [h]; norm_num
    · rw [hr]; norm_num
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool,
    K.all_mean hc hg (.inl rfl)]
  simp only [ht, Fintype.expect_const]
  norm_num

end
end Tuza.FullCut

namespace Tuza.FullCut

open Finset Sym2
variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- The numerical normalization condition of `Plan` follows from assigning
each distinct noncore closing to an ordinary input or to a block. In each
nonempty input graph a designated input has become a core edge. -/
theorem normalized_count (C ordinary : Edges V) (K : Fin k → Block V) (closing : Fin k → Sym2 V)
    (hc : ∀ e ∈ C, e ∈ ordinary ∨ ∃ j, e = closing j ∨ e ∈ (K j).inputs)
    (hd : ∀ j, (K j).inputs.Nonempty → ∃ e ∈ (K j).inputs, e ∉ C) :
    C.card ≤ ordinary.card + (∑ j, (K j).inputs.card) +
      (∑ j, if (K j).inputs = ∅ then 1 else 0) := by
  let J (j : Fin k) := C ∩ insert (closing j) (K j).inputs
  have hsub : C ⊆ ordinary ∪ univ.biUnion J := by
    intro e he
    rcases hc e he with ho | ⟨j,hj⟩
    · exact mem_union_left _ ho
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨j, mem_univ _, mem_inter.mpr ⟨he,mem_insert.mpr hj⟩⟩)
  have hJ (j : Fin k) :
      (J j).card ≤ (K j).inputs.card + (if (K j).inputs = ∅ then 1 else 0) := by
    by_cases he : (K j).inputs = ∅
    · simpa [he] using (card_le_card
        (show J j ⊆ insert (closing j) (K j).inputs from inter_subset_right))
    obtain ⟨e,hin,hout⟩ := hd j (nonempty_iff_ne_empty.mpr he)
    have hle : J j ⊆ insert (closing j) ((K j).inputs.erase e) := by
      intro f hf
      obtain ⟨hfc, hf'⟩ := mem_inter.mp hf
      exact mem_insert.mpr ((mem_insert.mp hf').imp_right fun h =>
        mem_erase.mpr ⟨ne_of_mem_of_not_mem hfc hout,h⟩)
    have hh := (card_le_card hle).trans (card_insert_le _ _)
    rw [card_erase_of_mem hin] at hh
    have := card_pos.mpr (show (K j).inputs.Nonempty from ⟨e,hin⟩)
    omega
  have hs := (card_biUnion_le (s := univ) (t := J)).trans (sum_le_sum (fun j _ => hJ j))
  rw [sum_add_distrib] at hs
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- The demand condition for a chosen block class. The common vertex is
listed first in the cyclic order of the single. -/
lemma two_through_vertex (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z)
    (R : Sym2 V → Prop) (h : ∀ e ∈ tri x y z, R e → x ∈ e) :
    ∃ S : Edges V, S.card ≤ 2 ∧ ∀ e ∈ tri x y z, R e → e ∈ S := by
  refine ⟨{s(x,y),s(z,x)},card_le_two,?_⟩
  intro e he hr
  have hv := h e he hr
  simp only [tri,mem_insert,mem_singleton] at he ⊢
  rcases he with rfl|rfl|rfl
  · exact .inl rfl
  · simp [hxy,hxz] at hv
  · exact .inr rfl

end Tuza.FullCut
