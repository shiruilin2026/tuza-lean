import Tuza.Direct20Total
import Tuza.Direct19All

/-! ## Sections 18–20. Retention in the restricted D′ transfer

The priority list may occur inside any larger sheet. Its heads use only
edges of the priority single. On that single all nominations are light,
so a simultaneous substitution cannot withdraw any of these edges.
For a light user opposite a large C, the second request is either funded
by the unique red or is served by the priority rule at the user. -/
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

open Draft19
namespace Book
variable {h} {D : Policy X} (R : Book D h K P)
    {A : Finset C.scarceSites} {a t : C.scarceSites} {π : Order V}
    {J : Type*} [Fintype J] {B : Draft19.Batch C J}
    {E H : Finset (Edges V)} {N : ∀ i : E, C.TicketSite i.val}
    {U : C.MarkBuy}

/-- A sheet with the original light nominations at every priority site. -/
def Stores (N : ∀ i : E, C.TicketSite i.val) : Prop :=
  ∀ a : C.scarceSites, ∃ ha : a.val ∈ E, N ⟨_,ha⟩ = R.tickets a

theorem initial : R.Stores R.tickets := fun a => ⟨a.property,rfl⟩

theorem stored (hs : R.Stores N) (j : E) (hj : j.val ∈ C.scarceSites) :
    N j = R.tickets ⟨_,hj⟩ := (hs ⟨_,hj⟩).choose_spec

theorem add_right (hs : R.Stores N) (M : ∀ i : H, C.TicketSite i.val) :
    R.Stores (splice N M) := by
  intro a
  obtain ⟨ha,he⟩ := hs a
  exact ⟨mem_union_left _ ha,(splice_left N M ⟨_,ha⟩).trans he⟩

theorem add_left (hs : R.Stores N) (M : ∀ i : H, C.TicketSite i.val) (hd : Disjoint H E) :
    R.Stores (splice M N) := by
  intro a
  obtain ⟨ha,he⟩ := hs a
  exact ⟨mem_union_right _ ha,(splice_right M N hd ⟨_,ha⟩).trans he⟩

theorem sub (he : e ∈ R.buy A π true σ c) : ∃ a : C.scarceSites, e ∈ a.val := by
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
  simp only [WeakBatch.piece,ite_true] at ha
  split at ha
  · exact (notMem_empty _ ha).elim
  exact ⟨a,(R.B.rule a).sub π c ha⟩

theorem safe (Z : B.Setup h N) (hs : R.Stores N)
    (hu : R.buy A π b σ c ⊆ U b σ c) (hg : ¬Disjoint T (R.buy A π b σ c)) :
    Z.handled hi U b σ c T := by
  obtain ⟨e,ht,he⟩ := not_disjoint_iff.mp hg
  apply Or.inl
  cases b
  · exact not_disjoint_iff.mpr ⟨_,ht,hu he⟩
  obtain ⟨a,ha⟩ := R.sub he
  refine ⟨_,ht,hu he,?_⟩
  rintro (i|⟨j,l⟩) hj hd
  · have hr := hj.1
    rw [Z.first,(B.use_spec h i).2.2.1] at hr
    contradiction
  rw [Z.other] at hd
  have hh : a.val = j.val := singleton_injective (h.feasible.owner (D.Y.face a).single (N j).single
    (show e ∈ support {a.val} by simpa using ha)
    (by rw [←hd]; simpa using (N j).demand l))
  have hb : ∀ l, ((N j).request l).role ≠ .both := by
    rw [R.stored hs j (hh ▸ a.property)]
    intro l
    rw [R.light]; decide
  have hr := hj.1
  rw [Z.other] at hr
  exact (hb _ hr).elim

include hi in
theorem internal (ha : D.permitted A) (l : (R.tickets t).contacts)
    (hr : D.Y.rate a = .C4) (hu : r ∉ D.Q a)
    (J : C.PriorityJoin a.val t.val e f r)
    (hn : ¬ K.secured true σ c {e,f,r}) :
    f ∈ R.buy A π true σ c := by
  have ht : t ∉ A := by
    intro hh
    exact (Finset.nonempty_iff_ne_empty.mp ⟨_,l.property⟩) (R.no_tickets ha hh)
  have he : e = D.Y.first a :=
    by_contra fun he => (D.Y.face a).blank _ J.first he _ (J.basic h.feasible)
  have hf : f = D.Y.first t :=
    by_contra fun hf => (D.Y.face t).blank _ J.second hf _ (J.flip.basic h.feasible)
  subst e f
  have hd := (D.Y.internal h hi D.L D.M D.pre X P D.Q a t J π).resolve_left (by
    rw [ScarceTable.obligation,hr,ScarceRate.demand]
    exact hu)
  rcases (R.B.rule t).payHead π c σ _ _ _ (partner J h.feasible) (fun _ _ => hd) hn with hh|hh
  · exact (R.B.batch.piece_sub A ht π σ).1 hh
  obtain ⟨N',hN,_⟩ := (R.B.batch.light (mem_biUnion.mpr ⟨t,mem_univ _,hh⟩)).nominate h.feasible
  exact (RestrictedPair.not_light h J N' hN).elim

/-- The only heads test left at other sites after installing the priority sheet. -/
def OtherHeads (Z : B.Setup h N) (hi : C.DistinctInputs) (U : C.MarkBuy) : Prop :=
  ∀ i : E, i.val ∉ C.scarceSites → ∀ l : (N i).contacts, ((N i).request l).role = .light →
    ∀ (a : C.scarceSites) p r, D.Y.rate a = .C4 →
      C.PriorityJoin a.val i.val p ((N i).request l).demand r →
      ¬ C.Dispensable i.val {p,((N i).request l).demand,r} →
      ∀ σ c, ¬ K.secured true σ c {p,((N i).request l).demand,r} →
        Z.handled hi U true σ c {p,((N i).request l).demand,r} ∨
        (∃ u, X.entry u = i.val ∧ X.ToRegular u {p,((N i).request l).demand,r}) ∨
        r ∈ D.Q a

theorem lightHeads (Z : B.Setup h N) (hs : R.Stores N) (ha : D.permitted A)
    (hu : ∀ σ c, R.buy A π true σ c ⊆ U true σ c)
    (hl : OtherHeads (K := K) (D := D) Z hi U) : Z.lightHeads X K hi D.Y D.Q U := by
  intro i
  by_cases ht : i.val ∈ C.scarceSites
  case neg => exact hl i ht
  rw [R.stored hs i ht]
  intro l _ a p r hr H _ σ c hn
  by_cases hq : r ∈ D.Q a
  · exact .inr (.inr hq)
  exact .inl (R.safe hi Z hs (hu σ c) (not_disjoint_iff.mpr
    ⟨_,by simp,R.internal hi ha l hr hq H hn⟩))

end Book

namespace Policy
variable {h} (D : Policy X) {J : Type*} [Fintype J] {B : Draft19.Batch C J}
    {E : Finset (Edges V)} {N : ∀ i : E, C.TicketSite i.val}
    {Z : B.Setup h N} (A : Z.Affected D.Y D.Q)

def exempt := univ.image (fun i => (A.receipt i).dest)

theorem approved : D.permitted (D.exempt A) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨A.priority i,by rw [A.sole,card_singleton]⟩

theorem exempt_count : (D.exempt A).card = A.senders.card := by
  rw [exempt,card_image_of_injective _ A.recipients,card_univ,Fintype.card_coe]

theorem receipts (H : ∀ i p q, C.Incidence (A.receipt i).dest.val T p q →
    b = true ∧ p = D.Y.first (A.receipt i).dest ∧ C.BasicKey p q ∧ q ∉ D.Q (A.receipt i).dest) :
    D.exceptions (D.exempt A) b T := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact H i

end Policy
end
end Tuza.ColorPlan.RegularIndex.Draft14.Direct20
