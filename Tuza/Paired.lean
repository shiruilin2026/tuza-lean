import Tuza.JointInputs
import Tuza.Conflict

/-! # Target books and their pairs of opposite inputs -/
namespace Tuza
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {d e a : Sym2 V} {b i j : PageGroup (Sym2 V)}

def Apart (d e : Sym2 V) := ∀ v ∈ d, v ∉ e

omit [Fintype V] [DecidableEq V] in
lemma Apart.symm (h : Apart d e) : Apart e d := fun v he hd => h v hd he

namespace ColorPlan

def zone (C : ColorPlan G F) (b : PageGroup (Sym2 V)) :=
  if b ∈ C.B then insert (C.extra b) (support b) else support b

theorem zones (C : ColorPlan G F) (h : IsFeasible (triangles G) F) :
    (F : Set (PageGroup (Sym2 V))).PairwiseDisjoint C.zone := by
  intro g hg k hk hne
  change Disjoint (C.zone g) (C.zone k)
  unfold zone
  by_cases ha : g ∈ C.B <;> by_cases hb : k ∈ C.B
  · rw [ite_eq_left ha,ite_eq_left hb]
    exact h.blocks_disjoint C.sub C.closes C.injective ha hb hne
  · rw [ite_eq_left ha,ite_eq_right hb]
    exact (C.rest_disjoint h (mem_sdiff.mpr ⟨hk,hb⟩) ha).symm
  · rw [ite_eq_right ha,ite_eq_left hb]
    exact C.rest_disjoint h (mem_sdiff.mpr ⟨hg,ha⟩) hb
  · rw [ite_eq_right ha,ite_eq_right hb]
    exact h.disjoint hg hk hne

theorem zone_owner (h : IsFeasible (triangles G) F) (hi : i ∈ F)
    (hj : j ∈ F) (hd : d ∈ C.zone i) (hd' : d ∈ C.zone j) : i = j := by
  by_contra hn
  exact disjoint_left.mp (C.zones h hi hj hn) hd hd'

theorem zone_on (hd : d ∈ C.zone i) {v : V} (hv : v ∈ d) : OnGroup i v := by
  unfold zone at hd
  split at hd
  next h => exact block_endpoint (C.closes _ h).1 hd hv
  next => exact ⟨_,hd,hv⟩

theorem zone_edge (h : IsFeasible (triangles G) F) (hi : i ∈ F)
    (hd : d ∈ C.zone i) : d ∈ G.edgeSet := by
  unfold zone at hd
  split at hd
  next hb => exact (h.valid _ hi).block_edge (C.closes _ hb).1 hd
  next => exact h.support_edge hi hd

/-- On four vertices each edge has only one opposite edge. -/
theorem unique_opposite (h : IsFeasible (triangles G) F) (hb : b ∈ books F)
    (hd : d ∈ C.zone b) (he : e ∈ C.zone b) (ha : a ∈ C.zone b)
    (hde : Apart d e) (hda : Apart d a) : e = a := by
  obtain ⟨hb,hc⟩ := mem_filter.mp hb
  obtain ⟨u,v,x,y,rfl,_,_⟩ := (h.valid _ hb).shape hc
  let K := ({u,v,x,y} : Finset V)
  have hh {t : Sym2 V} (ht : t ∈ C.zone {tri u v x,tri u v y}) :
      t.toFinset ⊆ K ∧ t.toFinset.card = 2 := by
    constructor
    · intro z hz
      simpa only [K,mem_insert,mem_singleton] using on_pair.mp (zone_on ht (mem_toFinset.mp hz))
    · induction t using Sym2.ind with | h l m =>
      have hne := (show G.Adj l m from zone_edge h hb ht).ne
      rw [Sym2.toFinset_mk_eq,card_pair hne]
  have hc : (K \ d.toFinset).card ≤ 2 := by
    rw [card_sdiff_of_subset (hh hd).1,(hh hd).2]
    have hs : K.card ≤ 4 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_three _)
    omega
  have hu {t : Sym2 V} (ht : t ∈ C.zone {tri u v x,tri u v y}) (hn : Apart d t) :
      t.toFinset = K \ d.toFinset := by
    refine eq_of_subset_of_card_le ?_ (by rw [(hh ht).2]; exact hc)
    intro z hz
    exact mem_sdiff.mpr ⟨(hh ht).1 hz,fun hz' =>
      hn z (mem_toFinset.mp hz') (mem_toFinset.mp hz)⟩
  have heq := (hu he hde).trans (hu ha hda).symm
  apply Sym2.ext
  intro z
  rw [← mem_toFinset,← mem_toFinset,heq]

/-- A pair is represented by its inputs. Their unique released sources
are recovered from the full coloring. -/
structure Paired (C : ColorPlan G F) (d e : Sym2 V) : Prop where
  ends : Apart d e
  target : ∃ b ∈ books F, d ∈ C.zone b ∧ e ∈ C.zone b

theorem Paired.symm (h : C.Paired d e) : C.Paired e d := by
  obtain ⟨b,hb,hd,he⟩ := h.target
  exact ⟨h.ends.symm,b,hb,he,hd⟩

theorem Paired.unique (h : IsFeasible (triangles G) F)
    (h₁ : C.Paired d e) (h₂ : C.Paired d a) : e = a := by
  obtain ⟨b,hb,hd,he⟩ := h₁.target
  obtain ⟨j,hj,hd',ha⟩ := h₂.target
  obtain rfl := zone_owner h (mem_filter.mp hb).1 (mem_filter.mp hj).1 hd hd'
  exact unique_opposite h hb hd he ha h₁.ends h₂.ends

end ColorPlan
end Tuza
