import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Typed strand pairings

Boundary points come from distinct input and output types. At closure the
circles are the connected components of the two matchings on the common ports.
-/

namespace SST.Penrose

structure Pairing (α : Type*) where
  partner : α → α
  involutive : Function.Involutive partner
  noFixedPoint : ∀ a, partner a ≠ a

structure PairingDiagram (m n : ℕ) where
  pairing : Pairing (Fin m ⊕ Fin n)
  loops : ℕ := 0

def PairingDiagram.identity (n : ℕ) : PairingDiagram n n where
  pairing := ⟨Sum.swap, by intro x; cases x <;> rfl, by intro x; cases x <;> simp⟩

def Pairing.relabel {α β : Type*} (p : Pairing α) (e : α ≃ β) : Pairing β where
  partner b := e (p.partner (e.symm b))
  involutive b := by
    dsimp only
    rw [e.symm_apply_apply, p.involutive (e.symm b), e.apply_symm_apply]
  noFixedPoint b h := p.noFixedPoint (e.symm b) (e.injective (h.trans (e.apply_symm_apply b).symm))

def Pairing.linked {α : Type*} (p q : Pairing α) (a b : α) : Prop :=
  p.partner a = b ∨ q.partner a = b

def Pairing.closure {α : Type*} (p q : Pairing α) : Setoid α :=
  Relation.EqvGen.setoid (p.linked q)

private theorem pairings_closure_map {α β : Type*} (p q : Pairing α) (p' q' : Pairing β)
    (f : α → β) (h : ∀ a b, p.linked q a b → p'.linked q' (f a) (f b))
    {a b : α} (hab : (p.closure q).r a b) : (p'.closure q').r (f a) (f b) := by
  change Relation.EqvGen (p.linked q) a b at hab
  change Relation.EqvGen (p'.linked q') (f a) (f b)
  induction hab with
  | rel a b h' => exact .rel _ _ (h a b h')
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

def Pairing.closureEquiv {α β : Type*} (p q : Pairing α) (e : α ≃ β) :
    Quotient (p.closure q) ≃ Quotient ((p.relabel e).closure (q.relabel e)) := by
  refine Quotient.congr e fun a b => ⟨?_, ?_⟩
  · apply pairings_closure_map
    intro x y h
    rcases h with hp | hq
    · exact Or.inl (by simpa only [Pairing.relabel, e.symm_apply_apply] using congrArg e hp)
    · exact Or.inr (by simpa only [Pairing.relabel, e.symm_apply_apply] using congrArg e hq)
  · intro h
    have hr : ∀ x y, (p.relabel e).linked (q.relabel e) x y → p.linked q (e.symm x) (e.symm y) := by
      intro x y hxy
      rcases hxy with hp | hq
      · exact Or.inl (by simpa only [Pairing.relabel, e.symm_apply_apply] using congrArg e.symm hp)
      · exact Or.inr (by simpa only [Pairing.relabel, e.symm_apply_apply] using congrArg e.symm hq)
    simpa using pairings_closure_map _ _ p q e.symm hr h

noncomputable def Pairing.closeCount {α : Type*} [Finite α] (p q : Pairing α) : ℕ :=
  Nat.card (Quotient (p.closure q))

theorem Pairing.closeCount_relabel {α β : Type*} [Finite α] [Finite β]
    (p q : Pairing α) (e : α ≃ β) :
    (p.relabel e).closeCount (q.relabel e) = p.closeCount q :=
  Nat.card_congr (p.closureEquiv q e).symm

noncomputable def Pairing.loopEval {α : Type*} [Finite α] (ν : ℤ) (p q : Pairing α) : ℤ :=
  ν ^ p.closeCount q

theorem Pairing.loopEval_relabel {α β : Type*} [Finite α] [Finite β]
    (ν : ℤ) (p q : Pairing α) (e : α ≃ β) :
    (p.relabel e).loopEval ν (q.relabel e) = p.loopEval ν q := by
  simp only [Pairing.loopEval, Pairing.closeCount_relabel]

/-- Disjoint pairing, before any choice of interleaving boundary orders. -/
def Pairing.disjoint {α β : Type*} (p : Pairing α) (q : Pairing β) : Pairing (α ⊕ β) where
  partner := Sum.map p.partner q.partner
  involutive a := by cases a <;> simp [Sum.map, p.involutive _, q.involutive _]
  noFixedPoint a := by cases a <;> simp [Sum.map, p.noFixedPoint _, q.noFixedPoint _]

namespace PairingDiagram

abbrev GluedPorts (m n k : ℕ) := Fin m ⊕ (Fin n ⊕ Fin k)

private def leftPorts {m n k : ℕ} : Fin m ⊕ Fin n → GluedPorts m n k := Sum.map id Sum.inl

private def outerPorts {m n k : ℕ} : Fin m ⊕ Fin k → GluedPorts m n k := Sum.map id Sum.inr

/-- Identify the intermediate boundary in the two matching diagrams. -/
def gluing {m n k : ℕ} (p : PairingDiagram m n) (q : PairingDiagram n k) :
    Setoid (GluedPorts m n k) := Relation.EqvGen.setoid fun a b =>
  (∃ i, a = leftPorts i ∧ b = leftPorts (p.pairing.partner i)) ∨
  (∃ i, a = Sum.inr i ∧ b = Sum.inr (q.pairing.partner i))

def boundaryConnectivity {m n k : ℕ} (p : PairingDiagram m n) (q : PairingDiagram n k) :
    Setoid (Fin m ⊕ Fin k) := Setoid.comap outerPorts (p.gluing q)

/-- A circle created at composition is a gluing component without an outer port. -/
def newCircles {m n k : ℕ} (p : PairingDiagram m n) (q : PairingDiagram n k) :=
  { c : Quotient (p.gluing q) // ∀ a : Fin m ⊕ Fin k, Quotient.mk _ (outerPorts a) ≠ c }

noncomputable def compositionLoops {m n k : ℕ} (p : PairingDiagram m n) (q : PairingDiagram n k) : ℕ :=
  p.loops + q.loops + Nat.card (p.newCircles q)

end PairingDiagram

end SST.Penrose
