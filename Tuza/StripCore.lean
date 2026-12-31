import Tuza.StripPair
import Tuza.PartResults

/-! # Removing a triangle whose intersecting triangles admit a two-edge cover

At every step the covering number drops by at most two while the packing
number drops by at least one. The deficit in the resulting bound belongs
to the remaining graph. It need not be the original graph's deficit.
-/
namespace Tuza
open Finset Components FullCut
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {J : PageGroup (Sym2 V)}

def PairReduced (G : SimpleGraph V) : Prop :=
  ¬∃ (T : Edges V) (f d : Sym2 V), T ∈ triangles G ∧
    ∀ U ∈ triangles G, f ∉ U → d ∉ U → Disjoint T U

theorem pair_reduction (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, triangles H ⊆ triangles G ∧ PairReduced H ∧
      packingNumber H ≤ packingNumber G ∧
      coveringNumber G ≤ coveringNumber H + 2 * (packingNumber G - packingNumber H) := by
  by_cases hn : PairReduced G
  · exact ⟨G,Subset.rfl,hn,le_rfl,by simp⟩
  obtain ⟨T,f,d,ht,his⟩ := not_not.mp hn
  obtain ⟨K,hk,hp,hc⟩ := strip_pair ht his
  obtain ⟨H,hs,hH,ha,hb⟩ := pair_reduction K
  exact ⟨H,hs.trans hk,hH,by omega,by omega⟩
termination_by packingNumber G

/-- No edge in a surviving triangle can have just one incident triangle. -/
theorem PairReduced.second (h : PairReduced G) {T : Edges V} {e : Sym2 V}
    (ht : T ∈ triangles G) (he : e ∈ T) :
    ∃ U ∈ triangles G, U ≠ T ∧ e ∈ U := by
  by_contra hh
  apply h
  have hc : (T.erase e).card = 2 := by
    rw [card_erase_of_mem he,triangles_triple G _ ht]
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp hc
  have heq : T = insert e {a,b} := by rw [← hab,insert_erase he]
  refine ⟨T,a,b,ht,?_⟩
  intro U hu ha hb
  refine disjoint_left.mpr ?_
  intro f hf hfu
  rw [heq,mem_insert,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl
  · exact hh ⟨U,hu,by rintro rfl; exact ha (by rw [heq]; simp),hfu⟩
  · exact ha hfu
  exact hb hfu

/-- A coefficient of two is sufficient to lift from the reduced graph. -/
theorem pair_reduction_bound (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, triangles H ⊆ triangles G ∧ PairReduced H ∧
      packingNumber H ≤ packingNumber G ∧
      68600 * coveringNumber G + 56937 * deficit (triangles H) +
      32927 * (packingNumber G - packingNumber H) ≤ 170127 * packingNumber G := by
  obtain ⟨H,hs,hH,hp,hc⟩ := pair_reduction G
  exact ⟨H,hs,hH,hp,by have := bound170127_deficit H; omega⟩

end
end Tuza
