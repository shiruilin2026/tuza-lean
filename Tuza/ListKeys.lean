import Tuza.BaseRigid

/-! # Class descriptions of the lists in Section 4

The key of an exterior red edge is the edge itself. A marked edge and
an unmarked input in the same block have the same key. No injectivity
of keys on reserve tips is assumed.
-/
namespace Tuza.ColorPlan
open Finset Sym2
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : GroupFamily (Sym2 V)} (C : ColorPlan G F)

/-- All contacts without bases, including reserves on block inputs. -/
def LooseKey (e k : Sym2 V) : Prop :=
  ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), ∃ r, C.Tag r k ∧ {e,f,r} ∈ triangles G

/-- Full contacts on spokes or singles. -/
def PlainKey (e k : Sym2 V) : Prop :=
  ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), ∃ r, C.Tag r k ∧ C.Red r ∧
    {e,f,r} ∈ triangles G

/-- A basic witness uses an exterior edge as key. -/
def BasicKey (e k : Sym2 V) : Prop :=
  k ∉ extended G F ∧ ∃ f ∈ occupied (F \ C.B) \ bases (F \ C.B), {e,f,k} ∈ triangles G

/-- Full contacts on released bases. -/
def BaseKey (e k : Sym2 V) : Prop :=
  ∃ f d r, C.Calls f d ∧ C.Tag r k ∧ C.Red r ∧ {e,f,r} ∈ triangles G

def AnyKey (e k : Sym2 V) : Prop := C.LooseKey e k ∨ C.BaseKey e k

variable {C} {e k : Sym2 V}

theorem BasicKey.plain (h : C.BasicKey e k) : C.PlainKey e k := by
  obtain ⟨he,f,hf,ht⟩ := h
  exact ⟨f,hf,k,.inl ⟨he,rfl⟩,.inl he,ht⟩

theorem PlainKey.loose (h : C.PlainKey e k) : C.LooseKey e k := by
  obtain ⟨f,hf,r,ht,_,hu⟩ := h
  exact ⟨f,hf,r,ht,hu⟩

theorem BasicKey.loose (h : C.BasicKey e k) : C.LooseKey e k := h.plain.loose

theorem PlainKey.any (h : C.PlainKey e k) : C.AnyKey e k := .inl h.loose

theorem BasicKey.any (h : C.BasicKey e k) : C.AnyKey e k := .inl h.loose

end Tuza.ColorPlan
