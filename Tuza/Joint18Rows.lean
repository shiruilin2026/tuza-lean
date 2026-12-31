import Tuza.Joint18Orient

/-! # Lifting a uniquely paired row to the account of all D′ uses -/
namespace Tuza.ColorPlan
open Finset Sym2 Tickets
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F} {D : Tickets.Tests V}
    {J : Type*} [Fintype J] {r u w v z a : V} {c : V → Bool} {b : Bool}


open FullCut
namespace PrimeBatch
variable (B : C.PrimeBatch J) (h : IsOptimal (triangles G) F) {i j k : J}

def Aligned (t : B.pairs ⊕ B.pairs) (N : C.Nomination) : Prop :=
  match t with
  | .inl T =>
    let S := (B.ends h T).source
    N.PairedAt S.r S.u S.w S.v
  | .inr T =>
    let S := (B.ends h T).source
    N.PairedAt S.r S.w S.u S.z

include h

theorem nominate_end (t : B.pairs ⊕ B.pairs) :
    ∃ N : C.Nomination, N.contact = B.contact (B.index h t) ∧
      N.role = .prime ∧ N.paired = true ∧ B.Aligned h t N := by
  cases t with
  | inl T =>
    let E := B.ends h T
    let S := E.source
    obtain ⟨N,hn,hc,_⟩ := S.pair.nominate h S.left S.meet₁.choose_spec.1
      S.meet₁.choose_spec.2 S.short₂
    exact ⟨N,hc.trans E.first,hn.prime,hn.paired,hn⟩
  | inr T =>
    let E := B.ends h T
    let S := E.source
    obtain ⟨N,hn,hc,_⟩ := S.pair.swap.nominate h S.right S.meet₂.choose_spec.1
      S.meet₂.choose_spec.2 S.short₁
    exact ⟨N,hc.trans E.second,hn.prime,hn.paired,hn⟩

theorem nominate (i : J) :
    ∃ N : C.Nomination, N.contact = B.contact i ∧ N.role = .prime ∧
      (N.paired = true ↔ B.request i ∈ B.pairs) ∧ ∀ t, B.index h t = i → B.Aligned h t N := by
  by_cases hi : B.request i ∈ B.pairs
  · obtain ⟨t,rfl⟩ := (B.indexed h i).mpr hi
    obtain ⟨N,hc,hr,hp,ha⟩ := B.nominate_end h t
    refine ⟨N,hc,hr,iff_of_true hp hi,?_⟩
    intro u hu
    rwa [B.index_inj h hu]
  have H : C.LightContact (B.contact i) := ⟨_,(B.rule i).single,(B.rule i).light⟩
  obtain ⟨N,hc,hr⟩ := H.nominate h.feasible
  have hf := N.free (by simp [hr,TicketRole.conditional])
  exact ⟨Nomination.prime N.use hf,hc,rfl,iff_of_false (by change false ≠ true; decide) hi,
    fun t ht => (hi ((B.indexed h i).mp ⟨t,ht⟩)).elim⟩

omit [Fintype J] in
theorem demand (i : J) {N : C.Nomination} (hc : N.contact = B.contact i) :
    N.demand ∈ B.single i := by
  obtain ⟨e,he,hw,_⟩ := (B.rule i).light
  obtain ⟨hw,_⟩ := mem_exteriorBases.mp hw
  obtain ⟨_,_,_,_,_,_,heq⟩ := C.mem_baseTriangles.mp hw
  have hh := N.own_demand h.feasible (B.rule i).single he (by rw [hc,heq]; simp)
  rwa [← hh]

omit [Fintype J] in
theorem contact_inj : Function.Injective B.contact := by
  intro i j he
  have H : C.LightContact (B.contact i) := ⟨_,(B.rule i).single,(B.rule i).light⟩
  obtain ⟨N,hc,_⟩ := H.nominate h.feasible
  exact B.unique (N.owner h.feasible (B.rule i).single (B.demand h i hc)
    (B.rule j).single (B.demand h j (hc.trans he)) N.mem_demand)

def row (i : J) := (B.nominate h i).choose

theorem row_contact (i : J) : (B.row h i).contact = B.contact i :=
  (B.nominate h i).choose_spec.1

theorem row_prime (i : J) : (B.row h i).role = .prime :=
  (B.nominate h i).choose_spec.2.1

theorem row_paired (i : J) : (B.row h i).paired = true ↔ B.request i ∈ B.pairs :=
  (B.nominate h i).choose_spec.2.2.1

theorem row_aligned (t) : B.Aligned h t (B.row h (B.index h t)) :=
  (B.nominate h _).choose_spec.2.2.2 t rfl

end PrimeBatch

end
end Tuza.ColorPlan

