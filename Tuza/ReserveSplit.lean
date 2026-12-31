import Tuza.ReserveCost
import Tuza.FullCut

/-! # Payment of marks at a block on tails

At most one agreement with an endpoint suffices to cover all its
active marks. A single specified active mark always has a successful
choice among the three pairs, regardless of the split.
-/
namespace Tuza.FullCut.Block
open Finset Sym2
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {K : Block V}
    {G : SimpleGraph V} {a b u v w t : V} {e : Sym2 V} {c : V → Bool}

def points (K : Block V) : Finset V := {K.u,K.v,K.w,K.z}

structure Complete (K : Block V) (G : SimpleGraph V) : Prop where
  four : K.points.card = 4
  actual : ∀ e ∈ K.edges, e ∈ G.edgeSet

theorem Complete.iff_edge (h : K.Complete G) :
    s(a,b) ∈ K.edges ↔ a ∈ K.points ∧ b ∈ K.points ∧ a ≠ b := by
  constructor
  · intro he
    have hne := (show G.Adj a b from h.actual _ he).ne
    simp only [points,edges,mem_insert,mem_singleton,Sym2.eq_iff] at he ⊢
    grind only
  simp only [points,edges,mem_insert,mem_singleton,Sym2.eq_iff]
  grind only

theorem some_pair (he : e ∈ K.edges) : ∃ i, e ∈ K.opposite i := by
  simp only [edges,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl 
  · exact ⟨0,by simp [opposite]⟩
  · exact ⟨1,by simp [opposite]⟩
  · exact ⟨2,by simp [opposite]⟩
  · exact ⟨2,by simp [opposite]⟩
  · exact ⟨1,by simp [opposite]⟩
  exact ⟨0,by simp [opposite]⟩

theorem Complete.one_paid (h : K.Complete G) (he : e ∈ K.edges)
    (hc : Cut.same c e = true) : ∃ i, e ∈ K.buy G false i c := by
  obtain ⟨i,hi⟩ := some_pair he
  refine ⟨i,?_⟩
  rw [buy]
  split
  · exact paid_mem (h.actual _ he) he hc
  exact hi

private theorem pair_eq {x y : V} (h₁ : x ∈ ({a,b} : Finset V))
    (h₂ : y ∈ ({a,b} : Finset V)) (hne : x ≠ y) : s(x,y) = s(a,b) := by
  simp only [mem_insert,mem_singleton,Sym2.eq_iff] at *
  grind only

theorem Complete.balanced (h : K.Complete G)
    (ha : (K.points.filter (fun i => c i = c a)).card = 2) :
    (Cut.select G c K.edges true).card = 2 := by
  let X := K.points.filter (fun i => c i = c a)
  let Y := K.points.filter (fun i => ¬ c i = c a)
  have hy : Y.card = 2 := by
    have H := card_filter_add_card_filter_not (s := K.points) (fun i => c i = c a)
    rw [ha,h.four] at H
    exact Nat.add_left_cancel H
  obtain ⟨p,q,hpq,heq⟩ := card_eq_two.mp (show X.card = 2 from ha)
  obtain ⟨r,s',hrs,her⟩ := card_eq_two.mp hy
  have hp := mem_filter.mp (show p ∈ X by simp [heq])
  have hq := mem_filter.mp (show q ∈ X by simp [heq])
  have hr := mem_filter.mp (show r ∈ Y by simp [her])
  have hs := mem_filter.mp (show s' ∈ Y by simp [her])
  have hne : s(p,q) ≠ s(r,s') := by
    intro e
    rcases Sym2.eq_iff.mp e with e|e
    · exact hr.2 (e.1 ▸ hp.2)
    exact hs.2 (e.1 ▸ hp.2)
  have eq : Cut.select G c K.edges true = {s(p,q),s(r,s')} := by
    apply Subset.antisymm
    · rintro e he
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨he,hc⟩ := mem_filter.mp he
        obtain ⟨hi,hj,hij⟩ := h.iff_edge.mp (Cut.mem_prune.mp he).1
        have hc' : c i = c j := by simpa using hc
        rw [mem_insert,mem_singleton]
        by_cases hc : c i = c a
        · left
          apply pair_eq _ _ hij <;> rw [← heq]
          · exact mem_filter.mpr ⟨hi,hc⟩
          · exact mem_filter.mpr ⟨hj,hc'.symm.trans hc⟩
        right
        apply pair_eq _ _ hij <;> rw [← her]
        · exact mem_filter.mpr ⟨hi,hc⟩
        · exact mem_filter.mpr ⟨hj,fun hh => hc (hc'.trans hh)⟩
    rw [insert_subset_iff,singleton_subset_iff]
    have h₁ := h.iff_edge.mpr ⟨hp.1,hq.1,hpq⟩
    have h₂ := h.iff_edge.mpr ⟨hr.1,hs.1,hrs⟩
    have hc : c r = c s' := by
      have aux : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j := by decide
      exact aux _ _ _ hr.2 hs.2
    exact ⟨paid_mem (h.actual _ h₁) h₁ (by simp [hp.2,hq.2]),
      paid_mem (h.actual _ h₂) h₂ (by simp [hc])⟩
  rw [eq,card_pair hne]

theorem Complete.few_paid (h : K.Complete G) (hf : Cut.few (K.points.erase a) a c)
    (he : s(a,b) ∈ K.edges) (hc : c b = c a) (i : Fin 3) :
    s(a,b) ∈ K.buy G false i c := by
  obtain ⟨ha,hb,hne⟩ := h.iff_edge.mp he
  have bal : (K.points.filter (fun j => c j = c a)).card = 2 := by
    let X := K.points.filter (fun j => c j = c a)
    have hax : a ∈ X := mem_filter.mpr ⟨ha,rfl⟩
    have hbx : b ∈ X := mem_filter.mpr ⟨hb,hc⟩
    have hE : X.erase a = (K.points.erase a).filter (fun j => c j = c a) := by
      ext i
      simp [X,and_assoc]
    have h₁ : (X.erase a).card ≤ 1 := hE.symm ▸ hf
    have h₂ := card_pos.mpr (show (X.erase a).Nonempty from ⟨b,mem_erase.mpr ⟨hne.symm,hbx⟩⟩)
    have h₃ := card_erase_add_one hax
    change X.card = _
    omega
  simpa [buy,h.balanced bal] using
    (paid_mem (h.actual _ he) he (show Cut.same c s(a,b) = true by simp [hc]))

end
end Tuza.FullCut.Block
