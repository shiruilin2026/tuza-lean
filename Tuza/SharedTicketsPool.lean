import Tuza.SharedTicketsDeploy

/-! # Local certification of purchases at distinct singles

A certificate examines the tickets at its own single. A witness for an
old hit can lie outside the single whenever it is not a single edge.
The short witness may be exchanged if its contact is the nominated
base contact or its unique basic spoke. -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {J : Type*} [Fintype J] {S T : Finset (Sym2 V)}
    {a b x y z w : V} {t : Bool} {c : V → Bool}
    (h : IsOptimal (triangles G) F)

namespace Nomination
variable (N : C.Nomination)

def simultaneous (c : V → Bool) : Prop :=
  N.role = .both ∧ N.active c ∧
    ∃ f r, C.NamedSpoke N.demand f r ∧ Simultaneous c N.demand f

end Nomination

namespace TicketSite
variable (P : C.TicketSite S)

def prepared (X : C.MarkBuy) := ∀ σ c, ∀ j, (P.request j).simultaneous c →
  (P.request j).demand ∈ X true σ c

def protectedBy (X : C.MarkBuy) (coin : Bool) (σ : C.B → Fin 3) (c : V → Bool)
    (T : Finset (Sym2 V)) :=
  if coin then ∃ e ∈ T, e ∈ X true σ c ∧
    (∀ U, {U} ∈ F → e ∈ U → S = U) ∧
    (∀ i, (P.request i).simultaneous c → (P.request i).demand = e →
      T = (P.request i).contact ∨ C.BasicSpoke e T)
  else ¬Disjoint T (X false σ c)

variable {K : C.BlockKit} (B : WeakBatch K) {E : Finset (Finset (Sym2 V))}
    (D : ∀ i : E, C.TicketSite i.val)
    (A : C.TicketSheet (Slots D ⊕ B.lights)) (U : A.Reserve)
    (Y : E → Order V → C.MarkBuy)
    (hr : ∀ j, A.row (.inl j) = row D j)
    (hl : ∀ i : B.lights, (A.row (.inr i)).contact = i.val ∧ (A.row (.inr i)).role = .light)
    (hy : ∀ i π, (D i).prepared (Y i π))

def pool (Y : E → Order V → C.MarkBuy) (π : Order V) : C.MarkBuy :=
  MarkBuy.pack (C := C) fun i => Y i π

theorem pool_sub (i : E) (π : Order V) (coin : Bool) (σ : C.B → Fin 3) (c : V → Bool) :
    Y i π coin σ c ⊆ pool Y π coin σ c :=
  subset_biUnion_of_mem (fun i => Y i π coin σ c) (mem_univ i)

theorem pool_price (p : E → ℚ) (hp : ∀ i, (𝔼 π, markBill (C := C) (Y i π)) +
    (∑ j, ((D i).request j).role.rate) ≤ p i) :
    (𝔼 π, markBill (C := C) (pool Y π)) + (∑ j : Slots D, (row D j).role.rate) ≤
      ∑ i, p i := by
  have hh := expect_le_expect (s := univ) fun π _ =>
    MarkBuy.pack_bound (C := C) (fun i => Y i π)
  rw [expect_sum_comm] at hh
  rw [charge]
  have hm := sum_le_sum (s := univ) fun i _ => hp i
  rw [sum_add_distrib] at hm
  exact le_trans (add_le_add hh le_rfl) hm

include hr hl

theorem trigger (j : Slots D ⊕ B.lights) (ht : A.trigger U j c) :
    ∃ i : E, ∃ k, A.row j = (D i).request k ∧ ((D i).request k).simultaneous c := by
  rcases j with ⟨i,k⟩|j
  · have hu : (A.row (.inl ⟨i,k⟩)).simultaneous c := ⟨ht.1,ht.2.1,ht.2.2.1⟩
    rw [hr] at hu
    exact ⟨i,k,hr _,hu⟩
  exact (by cases (hl j).2.symm.trans ht.1)

include hy in
theorem ready (π : Order V) : A.ready U (pool Y π) := by
  intro σ c j ht
  obtain ⟨i,k,he,hk⟩ := trigger B D A U hr hl j ht
  rw [he]
  exact pool_sub Y i π true σ c (hy i π σ c k hk)

theorem safe (i : E) (π : Order V) {σ : C.B → Fin 3} {coin : Bool}
    (hp : (D i).protectedBy (Y i π) coin σ c T) :
    A.safe U (pool Y π) coin σ c T := by
  cases coin
  · exact fun hd => hp (hd.mono_right (pool_sub Y i π false σ c))
  simp only [protectedBy,↓reduceIte] at hp
  obtain ⟨e,he,hx,ho,hh⟩ := hp
  refine ⟨e,he,pool_sub Y i π true σ c hx,?_⟩
  intro j ht hj
  obtain ⟨u,k,hk,hs⟩ := trigger B D A U hr hl j ht
  rw [hk] at hj ⊢
  have hi : i = u := Subtype.ext (ho _ (D u).single (hj ▸ (D u).demand k))
  subst u
  exact hh k hs hj

include h in
theorem retains (i : E) (π : Order V) {σ : C.B → Fin 3} {coin : Bool}
    (hp : (D i).protectedBy (Y i π) coin σ c T) :
    ¬Disjoint T (B.shared h A U (pool Y) π coin σ c) :=
  fun hh => A.retained h U _ (safe B D A U Y hr hl i π hp)
    (hh.mono_right (B.contains h A U (pool Y) π σ c coin))

omit hl in
include h in
theorem collects (X : Order V → C.MarkBuy) (i : E) (π : Order V)
    {σ : C.B → Fin 3} {coin : Bool} {j : (D i).contacts}
    (hp : ((D i).request j).required coin c)
    (hn : ¬ A.alone h.feasible U (.inl ⟨i,j⟩)) :
    ¬Disjoint ((D i).request j).contact (B.shared h A U X π coin σ c) := by
  have he : A.row (.inl ⟨i,j⟩) = (D i).request j := hr _
  rw [← he] at hp ⊢
  exact fun hh => A.requested h _ U _ σ hp hn
    (hh.mono_right (B.contains h A U X π σ c coin))

omit hl in
include h in
theorem light_heads (X : Order V → C.MarkBuy) (i : E) (π : Order V)
    {σ : C.B → Fin 3} {coin : Bool}
    (roles : ∀ j, ((D i).request j).role = .light ∨ ((D i).request j).role = .heads)
    (hu : ¬K.secured coin σ c T)
    (hp : coin = true ∧ ∃ j, T = ((D i).request j).contact ∧
      (((D i).request j).role = .heads →
        spin ((D i).request j).b ((D i).request j).y ((D i).request j).flag c)) :
    ¬Disjoint T (B.shared h A U X π coin σ c) := by
  obtain ⟨rfl,j,rfl,hs⟩ := hp
  apply collects h B D A U hr X i π
  · refine ⟨((D i).request j).activated h.feasible hu,?_⟩
    rcases roles j with hj|hj
    · rw [hj]
    rw [hj]; exact ⟨rfl,hs hj⟩
  intro hn
  have he := hn.1
  rw [hr] at he
  change ((D i).request j).role = .prime at he
  rcases roles j with hj|hj <;> simp [hj] at he

end TicketSite


end
end Tuza.ColorPlan

