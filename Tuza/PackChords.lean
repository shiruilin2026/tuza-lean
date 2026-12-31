import Tuza.Prepared

/-! # Witness packings after inserting one or two internal triangles -/
namespace Tuza
open Finset Sym2

theorem Prepared.chordEnds {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H D : GroupFamily (Sym2 V)} {a b c x y : V}
    {u0 u1 : V} (hn : [a,b,c,x,y].Nodup)
    (h0 : AtDemand G H D b x u0) (ht0 : u0 ∉ ({a,b,c,x,y} : Finset V))
    (h1 : AtDemand G H D c y u1) (ht1 : u1 ∉ ({a,b,c,x,y} : Finset V))
     :
    ∃ Q, Prepared G H D {tri a b c,tri a x y} Q 2 := by
  simp at hn
  have ma : a ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y} : Finset V) := by simp
  have hin0 := on_triangle ma mb mc
  have hin1 := on_triangle ma mx my
  have hq : Prepared G H D {tri a b c,tri a x y} ∅ 0 := .empty
  have hp0 : ∀ T ∈ ({tri a b c,tri a x y} : Finset _), Disjoint (tri b x u0) T := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨?_,?_⟩
    · exact outside_clear ht0 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    · exact outside_clear ht0 hin1 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h0 hp0 (by
    simp)
  have hp1 : ∀ T ∈ ({tri a b c,tri a x y} : Finset _), Disjoint (tri c y u1) T := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨?_,?_⟩
    · exact outside_clear ht1 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    · exact outside_clear ht1 hin1 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h1 hp1 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact outside_separate mc my mb mx ht1 ht0
      (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)))
  exact ⟨_,hq⟩

theorem Prepared.chordPath {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H D : GroupFamily (Sym2 V)} {a b c x y z : V}
    {u0 u1 u2 : V} (hn : [a,b,c,x,y,z].Nodup)
    (h0 : AtDemand G H D b x u0) (ht0 : u0 ∉ ({a,b,c,x,y,z} : Finset V))
    (h1 : AtDemand G H D b z u1) (ht1 : u1 ∉ ({a,b,c,x,y,z} : Finset V))
    (h2 : AtDemand G H D c y u2) (ht2 : u2 ∉ ({a,b,c,x,y,z} : Finset V))
    (hn01 : u0 ≠ u1) :
    ∃ Q, Prepared G H D {tri a b c,tri a x y} Q 3 := by
  simp at hn
  have ma : a ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mz : z ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have hin0 := on_triangle ma mb mc
  have hin1 := on_triangle ma mx my
  have hq : Prepared G H D {tri a b c,tri a x y} ∅ 0 := .empty
  have hp0 : ∀ T ∈ ({tri a b c,tri a x y} : Finset _), Disjoint (tri b x u0) T := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨?_,?_⟩
    · exact outside_clear ht0 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    · exact outside_clear ht0 hin1 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h0 hp0 (by
    simp)
  have hp1 : ∀ T ∈ ({tri a b c,tri a x y} : Finset _), Disjoint (tri b z u1) T := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨?_,?_⟩
    · exact outside_clear ht1 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    · exact outside_clear ht1 hin1 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h1 hp1 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact outside_separate mb mz mb mx ht1 ht0
      (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inl hn01.symm))
  have hp2 : ∀ T ∈ ({tri a b c,tri a x y} : Finset _), Disjoint (tri c y u2) T := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨?_,?_⟩
    · exact outside_clear ht2 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    · exact outside_clear ht2 hin1 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h2 hp2 (by
    simp only [forall_mem_insert,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨?_,?_⟩
    · exact outside_separate mc my mb mz ht2 ht1
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only))
    · exact outside_separate mc my mb mx ht2 ht0
        (by simp only [ne_eq,Sym2.eq_iff]; grind only) (.inr (by grind only)))
  exact ⟨_,hq⟩

theorem Prepared.chordPair {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {H D : GroupFamily (Sym2 V)} {a b c x y z : V}
    {u0 : V} (hn : [a,b,c,x,y,z].Nodup)
    (h0 : AtDemand G H D c y u0) (ht0 : u0 ∉ ({a,b,c,x,y,z} : Finset V))
     :
    ∃ Q, Prepared G H D {tri a b c,tri a x y,tri b x z} Q 1 := by
  simp at hn
  have ma : a ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mx : x ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have my : y ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have mz : z ∈ ({a,b,c,x,y,z} : Finset V) := by simp
  have hin0 := on_triangle ma mb mc
  have hin1 := on_triangle ma mx my
  have hin2 := on_triangle mb mx mz
  have hq : Prepared G H D {tri a b c,tri a x y,tri b x z} ∅ 0 := .empty
  have hp0 : ∀ T ∈ ({tri a b c,tri a x y,tri b x z} : Finset _), Disjoint (tri c y u0) T := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    refine ⟨?_,?_,?_⟩
    · exact outside_clear ht0 hin0 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    · exact outside_clear ht0 hin1 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
    · exact outside_clear ht0 hin2 (by simp only [tri,mem_insert,mem_singleton,Sym2.eq_iff]; grind only)
  have hq := hq.add h0 hp0 (by
    simp)
  exact ⟨_,hq⟩
end Tuza
