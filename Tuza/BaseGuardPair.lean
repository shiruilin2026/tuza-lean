import Tuza.BaseGuardCount

/-! # Exterior base contacts opposite a dispensable incidence (Lemma 13.6) -/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : GroupFamily (Sym2 V)} {C : ColorPlan G F}
    {S T : Finset (Sym2 V)} {f g a d r b e s p l t q k m : Sym2 V}
    {u v w x y z i j c : V}
    (h : IsOptimal (triangles G) F) (hinj : C.DistinctInputs)
    (J : C.GuardLink u v x w y) (B : C.GuardCertificate u v x w y a d r b e s)
    (hn : [u,v,w,x,y].Nodup)

/-- Opposite inputs always give a conflict. In an ordinary book this
follows since disjoint edges cannot occur on the same page. -/
theorem Paired.clashes (P : C.Paired d e) (hf : IsFeasible (triangles G) F) :
    C.Clashes d e := by
  obtain ⟨i,hi,hd,he⟩ := P.target
  by_cases hb : i ∈ C.B
  · exact .inr ⟨_,hb,hd,he,P.ends⟩
  rw [zone,ite_eq_right hb] at hd he
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  refine .inl ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hb⟩,hc⟩,hd,he,?_⟩
  have hop (X) (hx : X ∈ i) (hdx : d ∈ X) (hex : e ∈ X) : False := by
    obtain ⟨v,hv,hv'⟩ := common_vertex_in_triangle ((hf.valid _ hi).subset hx) hdx hex
    exact P.ends v hv hv'
  obtain ⟨X,Y,_,rfl⟩ := card_eq_two.mp hc
  simp only [support_pair,mem_union] at hd he
  have hx := hop X (by simp)
  have hy := hop Y (by simp)
  intro T ht
  rw [mem_insert,mem_singleton] at ht
  grind only

include h in
theorem ExteriorOption.not_join (L : C.PriorityJoin S T f g t)
    (A : C.ExteriorOption f t) : False := by
  obtain ⟨q,d,hq,htri⟩ := A.triangle
  obtain rfl := partner_of_same_red htri L.contact
  obtain ⟨i,hi,hqi,_⟩ := hq
  exact (mem_sdiff.mp (C.single_nonbase h.feasible L.right L.second)).2
    (mem_biUnion.mpr ⟨i,C.ordinary hi,hqi⟩)

namespace GuardCertificate
include h hinj J B hn

/-- The shared red forces the base edges through the common
tip. A paired input cannot be opposite a mark. -/
theorem no_shared_pair (U : C.SideBase (tri u v x) s(u,v) f p l t)
    (A : C.ExteriorOption s(u,v) t) (P : C.Paired l k) (hk : C.Calls q k) : False := by
  obtain ⟨_,_,_,htri⟩ := A.triangle
  obtain ⟨c,hc,hct⟩ := common_vertex_in_triangle htri
    (by simp : s(u,v) ∈ _) (by simp : t ∈ _)
  have hne : t ≠ s(v,w) := by
    rintro rfl
    exact A.not_join h J
  rcases U.contact.side with rfl|rfl
  · have he := B.inner_retained h J hn U
    obtain ⟨z,hz,hz'⟩ := B.inner_linked h hinj J hn U A.1
    rcases hz' with ⟨_,_,rfl,_⟩|⟨_,_,hp,ha⟩
    · simp at hn hz
      rw [Sym2.mem_iff] at hc hct
      grind only
    have hok := (P.clashes h.feasible).input_ok h.feasible hk B.second.red
    have hle := J.flip.retained_clash h hinj B.second U A.1 hne he hok
    have hde := B.pair.clashes h.feasible
    have heq := U.call.same_if_clash h hinj B.first.call (C.calls_free h.feasible B.second.call)
      hle.flip hde.flip (show z ∈ p by simp [hp]) (by simp [ha])
    rw [hp,ha,Sym2.eq_iff] at heq
    simp at hn
    grind only
  have ht := (B.outer_red h hinj J hn U A.1).resolve_left hne
  rw [ht,Sym2.mem_iff] at hct
  rw [Sym2.mem_iff] at hc
  simp at hn
  grind only

end GuardCertificate

include h hinj in
/-- Lemma 13.6(iii) without naming the vertices of the singles. -/
theorem CommonContact.guard_pair (W : C.CommonContact S T f g t) (ht : t ∉ extended G F)
    (hd : C.Dispensable T {f,g,t}) (U : C.SideBase S f e p l r)
    (A : C.ExteriorOption f r) (P : C.Paired l k) (hk : C.Calls q k) : False := by
  have L := W.join ht
  obtain ⟨u,v,w,x,y,rfl,rfl,rfl,rfl,rfl,hn⟩ := L.shape h.feasible
  rw [← book_sides] at hd
  obtain ⟨_,_,_,_,_,_,M⟩ := GuardLink.certificate L h hinj hd
  exact M.no_shared_pair h hinj L hn U A P hk

end Tuza.ColorPlan
