import Tuza.ChordPayment

/-! # Exposing the choices for one chord when an end needs a base (§5) -/

namespace Tuza.ColorPlan.ThreeFrame
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F H : GroupFamily (Sym2 V)} {C : ColorPlan G F} {E : Finset (Sym2 V)}
    {a b c x y z u v w : V} {d r s t : Sym2 V}
    (M : C.ThreeFrame E a b c x y z) (h : IsOptimal (triangles G) F)
    (hinj : C.DistinctInputs) (L : C.OmittedSet E)
    (q : OuterEdge G F x y) (honly : C.OnlyXY x y z)

include M h honly
theorem base_end_external (hk : C.BasicKey s(b,x) s(x,y))
    (W : C.BaseOption b x u d r) : u ∉ sixPoints a b c x y z := by
  have hbx : s(b,x) ∈ tri a b x := by simp [tri]
  intro hu
  obtain ⟨f,_,heq⟩ := W.data
  obtain ⟨k,hr⟩ := W.tag
  have ht : {s(b,x),f,r} ∈ triangles G := heq ▸ W.triangle
  have hend : u ∈ f ∧ u ∈ r := by
    rcases W.ends_data heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have hxy := (M.internal_on_path h.feasible honly (by simp) ht hr hend.1 hend.2
    (by simpa [sixPoints] using hu)).1
  exact W.not_key h M.abx hbx hk (by rw [heq,← hxy]; simp)

include q hinj L in
theorem blocked_end (B : C.AllPair b c z) (hk : C.BasicKey s(b,x) s(x,y))
    (hb : Two (C.BaseKey s(b,x))) : False := by
  obtain ⟨v,w,s,t,hv,hw,hvw,hst⟩ := B.middle_tips h M.bcz
  obtain ⟨u,d,r,W,huv,hrs⟩ := M.end_avoid h honly hb hv.witness
  have hrt := M.end_far h honly W hw.witness
  have hu := M.base_end_external h honly hk W
  have hbx : s(b,x) ∈ tri a b x := by simp [tri]
  have outer (e) : C.Separate e s(x,y) := (Separate.of_out q.2).flip
  have hsp : C.SparseRequests {r,s,t,s(x,y)} := by
    have h₀ : C.SparseRequests {t,s(x,y)} :=
      (SparseRequests.one C _).add (by simpa using outer t)
    have h₁ : C.SparseRequests {s,t,s(x,y)} :=
      h₀.add (by simpa using And.intro hst (outer s))
    exact h₁.add (by simpa using And.intro hrs ⟨hrt,outer r⟩)
  have hred : ∀ e ∈ ({r,s,t,s(x,y)} : Finset _), C.Red e := by
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨W.red,hv.red,hw.red,.inl q.2⟩
  have hc : ∀ e ∈ ({r,s,t,s(x,y)} : Finset _), C.InputOK d e := by
    obtain ⟨_,hcall,_⟩ := W.data
    simp only [forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨W.compatible h M.abx hbx,hv.compat hcall,hw.compat hcall,.outside q.2⟩
  obtain ⟨H,U,ho,hsub,hfree,R⟩ := W.expose h M.abx hbx (by simp) hsp hred hc
  have hn := M.nodup
  simp at hn
  have hs : s ≠ s(x,y) := by
    rcases hv.witness.side with he|he <;> rw [he,ne_eq,Sym2.eq_iff] <;> grind only
  have ht : t ≠ s(x,y) := by
    rcases hw.witness.side with he|he <;> rw [he,ne_eq,Sym2.eq_iff] <;> grind only
  have hsf := hfree s (by simp)
  have htf := hfree t (by simp)
  obtain ⟨h₁,he₁⟩ := M.ready_only h ho hsub honly (by simp [book_sides]) hv.witness hs hsf
  obtain ⟨h₂,he₂⟩ := M.ready_only h ho hsub honly (by simp [book_sides]) hw.witness ht htf
  have hrf := hfree r (by simp)
  exact M.single_chord_pay h ho hsub q (hfree _ (by simp)) R hu
    (ne_of_mem_of_not_mem W.extended_mem q.2)
    (M.end_input_middle h hinj L W ho hsub hrf R.off hu (.inl rfl) hv.witness he₁ hsf hv.red)
    (M.end_input_middle h hinj L W ho hsub hrf R.off hu (.inr rfl) hw.witness he₂ htf hw.red)
    h₁ he₁ h₂ he₂ huv hvw

end Tuza.ColorPlan.ThreeFrame
