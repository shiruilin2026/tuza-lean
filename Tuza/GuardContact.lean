import Tuza.CompatiblePages
import Tuza.BaseBatch
import Tuza.Structured

/-! # A contact from a regular single to any other single (§6.4)

The cost of freeing a single choice is two. Consequently a second
common witness suffices without any assumption on the other single.
-/
namespace Tuza.ColorPlan
open Finset Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F}
  {S T R : Finset (Sym2 V)} {m a b r k e f s l t q g d : Sym2 V}

/-- A common tagged contact, regular at the first single. -/
structure GuardAt (C : ColorPlan G F) (S T : Finset (Sym2 V)) (m : Sym2 V)
    (R : Finset (Sym2 V)) (a b r k : Sym2 V) : Prop where
  regular : C.Regular S m R
  other : {T} ∈ F
  ne : S ≠ T
  first : a ∈ S
  second : b ∈ T
  triad : {a,b,r} ∈ triangles G
  tag : C.Tag r k

/-- One of the two base contacts of the transversal at T. -/
structure GuardArm (C : ColorPlan G F) (T : Finset (Sym2 V))
    (b k f g t q d : Sym2 V) : Prop where
  demand : f ∈ T
  diff : f ≠ b
  triad : {f,g,t} ∈ triangles G
  source : C.Calls g d
  tag : C.Tag t q
  distinct : k ≠ q

namespace Regular

theorem avoid_in (L : C.Regular S m R) (h : IsFeasible (triangles G) F)
    (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H) : Avoidable H (R.erase m) := by
  intro j hj
  by_cases hm : j ∈ F \ C.B
  · exact L.avoidable h j hm
  obtain ⟨u,hu⟩ := (ho.valid _ hj).nonempty
  refine ⟨u,hu,disjoint_left.mpr fun e he heu => ?_⟩
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp (L.occupied (mem_erase.mp he).2)
  exact hm ((ho.owner (hsub hi) hj hei (subset_support hu heu)) ▸ hi)

theorem one_spoke (L : C.Regular S m R)
    (ho : IsFeasible (triangles G) H) (hsub : F \ C.B ⊆ H)
    {j} (hj : j ∈ H) : (R.erase m ∩ support j).card ≤ 1 := by
  obtain ⟨x,y,z,i,p,rfl,rfl,hc⟩ := L.choice
  have hit (e) (he : e ∈ (tri x y z).erase s(x,y) ∩ support j) :
      (j = i ∧ e = s(x,z)) ∨ (j = p ∧ e = s(y,z)) := by
    obtain ⟨he,hj'⟩ := mem_inter.mp he
    obtain ⟨hn,he⟩ := mem_erase.mp he
    rw [book_sides,mem_insert,mem_insert,mem_singleton] at he
    rcases he.resolve_left hn with rfl|rfl
    · exact .inl ⟨ho.owner hj (hsub (mem_filter.mp hc.left).1) hj' hc.first,rfl⟩
    · exact .inr ⟨ho.owner hj (hsub (mem_filter.mp hc.right).1) hj' hc.second,rfl⟩
  refine card_le_one.mpr fun e he f hf => ?_
  have h₁ := hit e he
  have h₂ := hit f hf
  have h₃ := hc.diff
  grind only

end Regular

namespace GuardAt
variable (J : C.GuardAt S T m R a b r k) (h : IsFeasible (triangles G) F)
include J h

theorem sep : Disjoint S T := by
  simpa using (show Disjoint (support {S}) (support {T}) from
    h.disjoint J.regular.single J.other (by simpa using J.ne))

theorem demand : a ≠ m := by
  intro ha
  exact J.regular.clear k ⟨b,C.single_nonbase h J.other J.second,r,J.tag,by rw [← ha]; exact J.triad⟩

theorem other_demand : ∃ e ∈ S, e ≠ a ∧ e ≠ m := by
  have hsub : ({a,m} : Finset _) ⊆ S := insert_subset J.first (singleton_subset_iff.mpr J.regular.unused)
  have hc : (S \ {a,m}).card = 1 := by
    rw [card_sdiff_of_subset hsub,card_pair (J.demand h),
      triangles_triple _ _ ((h.valid _ J.regular.single).subset (mem_singleton_self _))]
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (S \ {a,m}).card by omega)
  exact ⟨e,(mem_sdiff.mp he).1,by simpa using (mem_sdiff.mp he).2⟩

theorem cross (he : e ∈ T) : e ∉ R := by
  intro heR
  have heq := J.regular.only_single heR (mem_biUnion.mpr ⟨_,C.single_ordinary J.other,by simpa using he⟩)
  exact disjoint_right.mp (J.sep h) he (heq.symm ▸ J.regular.unused)

theorem clear (he : e ∈ S) (hem : e ≠ m) (hf : f ∈ T) (hs : C.Tag s l) :
    Disjoint R ({e,f,s} : Finset _) := by
  refine disjoint_right.mpr fun x hx hxR => ?_
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact hem (J.regular.only_single hxR
      (mem_biUnion.mpr ⟨_,C.single_ordinary J.regular.single,by simpa using he⟩))
  · exact J.cross h hf hxR
  · exact C.tag_out h hs (J.regular.occupied hxR)

theorem initial : Disjoint R ({a,b,r} : Finset _) :=
  J.clear h J.first (J.demand h) J.second J.tag

omit h in
theorem deleted (hsub : F \ C.B ⊆ H) :
    ({{S},{T}} : GroupFamily _) ⊆ H ∧ score {{S},{T}} = 6 := by
  have hne : ({S} : PageGroup _) ≠ {T} := fun he => J.ne (singleton_injective he)
  refine ⟨insert_subset (hsub (C.single_ordinary J.regular.single))
    (singleton_subset_iff.mpr (hsub (C.single_ordinary J.other))),?_⟩
  rw [show ({{S},{T}} : GroupFamily _) = {{S}} ∪ {{T}} by simp,
    score_union (disjoint_singleton_left.mpr (by simpa using hne)),score_single,score_single]

end GuardAt

theorem three_disjoint {W Y : Finset (Sym2 V)}
    (hr : R ∈ triangles G) (hw : W ∈ triangles G) (hy : Y ∈ triangles G)
    (hrw : Disjoint R W) (hry : Disjoint R Y) (hwy : Disjoint W Y) :
    IsPacking (triangles G) {R,W,Y} ∧ ({R,W,Y} : Finset _).card = 3 := by
  have neq {p q} (hp : p ∈ triangles G) (hd : Disjoint p q) : p ≠ q := by
    obtain ⟨e,he⟩ := (triangles_triple G).ne hp
    exact fun heq => disjoint_left.mp hd he (heq ▸ he)
  constructor
  · refine IsPacking.insert ?_ hr (by simp [hrw,hry])
    exact ((empty_packing _).insert hy (by simp)).insert hw (by simpa using hwy)
  · simp [neq hr hrw,neq hr hry,neq hw hwy]

namespace GuardAt
variable (J : C.GuardAt S T m R a b r k) (h : IsOptimal (triangles G) F)
include J h

theorem witness_external (he : e ∈ S) (hea : e ≠ a) (hem : e ≠ m)
    (A : C.LooseWitness e f s l) (hkl : k ≠ l) : f ∉ T := by
  intro hf
  obtain ⟨H,ho,hsub,hr,hs,hdis,_⟩ := C.expose_opposite h J.regular.single J.first he hea.symm
    J.triad A.triangle (C.single_nonbase h.feasible J.other J.second) A.partner J.tag A.tag hkl
  obtain ⟨hD,hsc⟩ := J.deleted hsub
  obtain ⟨hp,hp3⟩ := three_disjoint J.regular.triangle J.triad A.triangle (J.initial h.feasible)
    (J.clear h.feasible he hem hf A.tag) hdis
  have hav := J.regular.avoid_in h.feasible ho.feasible hsub
  have hle : ((R.erase m) ∩ occupied (H \ {{S},{T}})).card ≤ 2 :=
    (card_le_card inter_subset_left).trans J.regular.count.le
  refine ho.many_avoidable (triangles_triple G) hD hp (empty_packing _) (by simp)
    (X := R.erase m) (fun j hj => hav j (mem_sdiff.mp hj).1) ?_ (by simp) ?_ ?_
  · intro x hx hxo
    have hsd : S ⊆ occupied ({{S},{T}} : GroupFamily _) := IsFeasible.single_sub (by simp)
    have htd : T ⊆ occupied ({{S},{T}} : GroupFamily _) := IsFeasible.single_sub (by simp)
    have ha := hsd J.first
    have hb := htd J.second
    have he' := hsd he
    have hf' := htd hf
    have hm := hsd J.regular.unused
    simp only [biUnion_insert,singleton_biUnion,id_eq,mem_union,mem_insert,mem_singleton] at hx
    rw [mem_erase]
    grind only
  · rw [hsc,hp3,card_empty]; omega
  · rw [hsc,hp3,card_empty]; omega

end GuardAt
end Tuza.ColorPlan
