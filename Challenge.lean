module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SampleCompression

open scoped Classical

variable {α : Type*}

def IsConsistent (C : Set α) (S : Finset (α × Bool)) : Prop :=
  ∀ p ∈ S, (p.1 ∈ C ↔ p.2 = true)

def IsRealizable (𝒞 : Set (Set α)) (S : Finset (α × Bool)) : Prop :=
  ∃ C ∈ 𝒞, IsConsistent C S

def HasSampleCompression (𝒞 : Set (Set α)) (k b : ℕ) : Prop :=
  ∃ (κ : Finset (α × Bool) → Finset (α × Bool) × List Bool)
    (ρ : Finset (α × Bool) → List Bool → Set α),
    ∀ S, IsRealizable 𝒞 S →
      (κ S).1 ⊆ S ∧ (κ S).1.card ≤ k ∧
      (κ S).2.length ≤ b ∧ IsConsistent (ρ (κ S).1 (κ S).2) S

def Shatters (𝒞 : Set (Set α)) (s : Finset α) : Prop :=
  ∀ A : Set α, ∃ C ∈ 𝒞, ∀ x ∈ s, (x ∈ C ↔ x ∈ A)

def HasVCDimAtMost (𝒞 : Set (Set α)) (d : ℕ) : Prop :=
  ∀ s : Finset α, Shatters 𝒞 s → s.card ≤ d

def flipped (B C : Set α) : Set α :=
  {x | ¬ (x ∈ B ↔ x ∈ C)}

def Deletions (𝒞 : Set (Set α)) (B : Set α) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∃ D ∈ 𝒞, a ∉ flipped B D ∧
    ∀ x ∈ s, x ≠ a → x ∈ flipped B D

def forced (𝒞 : Set (Set α)) (B : Set α) (t : Finset α) : Set α :=
  {x | ∀ D ∈ 𝒞, (∀ a ∈ t, a ∈ flipped B D) → x ∈ flipped B D}

theorem intersection_closed (𝒞 : Set (Set α)) (d : ℕ)
    (hv : HasVCDimAtMost 𝒞 d)
    (hc : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞) :
    HasSampleCompression 𝒞 d 0 := by
  sorry

section Ordered

variable [LinearOrder α]

def SingleRun (C : Set α) : Prop :=
  ∃ b : Bool, ∀ x y z : α, x ≤ y → y ≤ z →
    (x ∈ C ↔ b = true) → (z ∈ C ↔ b = true) →
    (y ∈ C ↔ b = true)

theorem cyclic_intervals (𝒞 : Set (Set α))
    (h : ∀ C ∈ 𝒞, SingleRun C) :
    HasSampleCompression 𝒞 2 0 := by
  sorry

end Ordered

end SampleCompression
