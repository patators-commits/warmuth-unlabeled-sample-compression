module

public import WarmuthUnlabeledSampleCompression.Defs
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

theorem assemble (𝒞 : Set (Set α)) (k : ℕ)
    (R : Finset (α × Bool) → Set α)
    (h : ∀ S : Finset (α × Bool), IsRealizable 𝒞 S →
      ∃ T : Finset (α × Bool),
        T ⊆ S ∧ T.card ≤ k ∧ IsConsistent (R T) S) :
    HasSampleCompression 𝒞 k 0 := by
  have H (S : Finset (α × Bool)) :
      ∃ T : Finset (α × Bool), IsRealizable 𝒞 S →
        T ⊆ S ∧ T.card ≤ k ∧ IsConsistent (R T) S := by
    by_cases hs : IsRealizable 𝒞 S
    · obtain ⟨T, hT⟩ := h S hs
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun hr => (hs hr).elim⟩
  refine ⟨fun S => (Classical.choose (H S), []),
    fun T _ => R T, ?_⟩
  intro S hs
  obtain ⟨h₁, h₂, h₃⟩ := Classical.choose_spec (H S) hs
  exact ⟨h₁, h₂, Nat.le_refl 0, h₃⟩

theorem minimal_generators
    (𝒞 : Set (Set α)) (B : Set α) (s : Finset α) :
    ∃ t : Finset α, t ⊆ s ∧
      (∀ D ∈ 𝒞, (∀ a ∈ t, a ∈ flipped B D) →
        ∀ x ∈ s, x ∈ flipped B D) ∧ Deletions 𝒞 B t := by
  let P (t : Finset α) : Prop :=
    ∀ D ∈ 𝒞, (∀ a ∈ t, a ∈ flipped B D) →
      ∀ x ∈ s, x ∈ flipped B D
  let Q := s.powerset.filter P
  have hs : s ∈ Q := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.Subset.refl s),
      fun _ _ h => h⟩
  obtain ⟨t, ht, hmin⟩ :=
    Finset.exists_min_image Q Finset.card ⟨s, hs⟩
  have hts : t ⊆ s :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hg : P t := (Finset.mem_filter.mp ht).2
  refine ⟨t, hts, hg, ?_⟩
  intro a ha
  by_contra hn
  have he : t.erase a ⊆ s := by
    intro x hx
    exact hts (Finset.mem_erase.mp hx).2
  have hp : P (t.erase a) := by
    intro D hD hE
    apply hg D hD
    intro x hx
    by_cases hxa : x = a
    · subst x
      by_contra hmiss
      apply hn
      refine ⟨D, hD, hmiss, ?_⟩
      intro y hy hya
      exact hE y (Finset.mem_erase.mpr ⟨hya, hy⟩)
    · exact hE x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  have heQ : t.erase a ∈ Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr he, hp⟩
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem ha))
    (hmin (t.erase a) heQ)

theorem of_deletion_bound (𝒞 : Set (Set α)) (B : Set α) (k : ℕ)
    (bound : ∀ s : Finset α,
      (∃ C ∈ 𝒞, ∀ x ∈ s, x ∈ flipped B C) →
      Deletions 𝒞 B s → s.card ≤ k) :
    HasSampleCompression 𝒞 k 0 := by
  apply assemble 𝒞 k
    (fun T => flipped B (forced 𝒞 B (T.image Prod.fst)))
  rintro S ⟨C, hC, hc⟩
  let s := (S.image Prod.fst).filter (fun x => x ∈ flipped B C)
  obtain ⟨t, hts, hg, hd⟩ := minimal_generators 𝒞 B s
  have ht : ∀ x ∈ t, x ∈ flipped B C := by
    intro x hx
    exact (Finset.mem_filter.mp (hts hx)).2
  have hk : t.card ≤ k := bound t ⟨C, hC, ht⟩ hd
  let f : α → α × Bool := fun x => (x, decide (x ∈ C))
  have hf : ∀ x ∈ s, f x ∈ S := by
    intro x hx
    obtain ⟨⟨y, b⟩, hy, he⟩ :=
      Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    change y = x at he
    subst y
    have h := hc (x, b) hy
    change (x ∈ C ↔ b = true) at h
    cases b
    · have hn : x ∉ C := by simpa using h
      simpa [f, hn] using hy
    · have hp : x ∈ C := h.mpr rfl
      simpa [f, hp] using hy
  have hproj : (t.image f).image Prod.fst = t := by
    apply Finset.ext
    intro x
    simp [Finset.image_image, Function.comp_def, f]
  refine ⟨t.image f, ?_, Finset.card_image_le.trans hk, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact hf x (hts hx)
  · intro p hp
    rw [hproj]
    have he : p.1 ∈ forced 𝒞 B t ↔ p.1 ∈ flipped B C := by
      constructor
      · intro h
        exact h C hC ht
      · intro h D hD hT
        apply hg D hD hT p.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hp, h⟩
    refine Iff.trans ?_ (hc p hp)
    change (¬ (p.1 ∈ B ↔ p.1 ∈ forced 𝒞 B t)) ↔ p.1 ∈ C
    rw [he]
    by_cases hb : p.1 ∈ B <;> simp [flipped, hb]

theorem vc_dimension_one (𝒞 : Set (Set α))
    (hv : HasVCDimAtMost 𝒞 1) :
    HasSampleCompression 𝒞 1 0 := by
  by_cases hex : 𝒞.Nonempty
  · obtain ⟨B, hB⟩ := hex
    apply of_deletion_bound 𝒞 B 1
    rintro s ⟨C, hC, hf⟩ hd
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    have hp : Shatters 𝒞 ({a, b} : Finset α) := by
      intro A
      have pack (D : Set α) (hD : D ∈ 𝒞)
          (h₁ : a ∈ flipped B D ↔ a ∈ flipped B A)
          (h₂ : b ∈ flipped B D ↔ b ∈ flipped B A) :
          ∃ E ∈ 𝒞, ∀ x ∈ ({a, b} : Finset α), (x ∈ E ↔ x ∈ A) := by
        refine ⟨D, hD, ?_⟩
        intro x hx
        have e : x ∈ flipped B D ↔ x ∈ flipped B A := by
          rcases Finset.mem_insert.mp hx with h | h
          · rw [h]
            exact h₁
          · rw [Finset.mem_singleton.mp h]
            exact h₂
        by_cases h : x ∈ B
        · simpa [flipped, h] using (not_congr e)
        · simpa [flipped, h] using e
      by_cases u : a ∈ flipped B A
      · by_cases v : b ∈ flipped B A
        · exact pack C hC (iff_of_true (hf a ha) u)
            (iff_of_true (hf b hb) v)
        · obtain ⟨D, hD, hn, hr⟩ := hd b hb
          exact pack D hD (iff_of_true (hr a ha hab) u)
            (iff_of_false hn v)
      · by_cases v : b ∈ flipped B A
        · obtain ⟨D, hD, hn, hr⟩ := hd a ha
          exact pack D hD (iff_of_false hn u)
            (iff_of_true (hr b hb (Ne.symm hab)) v)
        · have hz (x : α) : x ∉ flipped B B := by simp [flipped]
          exact pack B hB (iff_of_false (hz a) u)
            (iff_of_false (hz b) v)
    exact hab (Finset.card_le_one.mp (hv _ hp) a (by simp) b (by simp))
  · apply assemble 𝒞 1 (fun _ => ∅)
    rintro S ⟨C, hC, _⟩
    exact (hex ⟨C, hC⟩).elim

theorem intersection_closed (𝒞 : Set (Set α)) (d : ℕ)
    (hv : HasVCDimAtMost 𝒞 d)
    (hc : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞) :
    HasSampleCompression 𝒞 d 0 := by
  apply of_deletion_bound 𝒞 ∅ d
  intro s htop hd
  have hfull : ∃ C ∈ 𝒞, ∀ x ∈ s, x ∈ C := by
    simpa [flipped] using htop
  have hdel : ∀ a ∈ s, ∃ D ∈ 𝒞, a ∉ D ∧
      ∀ x ∈ s, x ≠ a → x ∈ D := by
    simpa [Deletions, flipped] using hd
  apply hv s
  intro A
  have aux : ∀ t : Finset α, t ⊆ s →
      ∃ C ∈ 𝒞, ∀ x ∈ s, (x ∈ C ↔ x ∉ t) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨C, hC, hh⟩ := hfull
      refine ⟨C, hC, ?_⟩
      intro x hx
      simp [hh x hx]
    | @insert a t _ ih =>
      intro hsub
      have ht : t ⊆ s := by
        intro x hx
        exact hsub (Finset.mem_insert.mpr (Or.inr hx))
      obtain ⟨C, hC, htrace⟩ := ih ht
      obtain ⟨D, hD, hn, hr⟩ :=
        hdel a (hsub (Finset.mem_insert_self a t))
      refine ⟨C ∩ D, hc C hC D hD, ?_⟩
      intro x hx
      by_cases e : x = a
      · subst x
        simp [hn]
      · simp [e, htrace x hx, hr x hx e]
  obtain ⟨C, hC, htrace⟩ :=
    aux (s.filter (fun x => x ∉ A)) (Finset.filter_subset _ _)
  refine ⟨C, hC, ?_⟩
  intro x hx
  simpa [hx] using htrace x hx

theorem bool_ext_true {a b : Bool}
    (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem bool_other {a b : Bool}
    (h : a ≠ b) : a = (!b) := by
  cases a <;> cases b <;> simp_all

section Ordered

variable [LinearOrder α]

theorem cyclic_intervals (𝒞 : Set (Set α))
    (h : ∀ C ∈ 𝒞, SingleRun C) :
    HasSampleCompression 𝒞 2 0 := by
  let R : Finset (α × Bool) → Set α := fun T =>
    {x | (∃ p ∈ T, p.2 = true) ↔
      ∃ p ∈ T, ∃ q ∈ T, p.1 ≤ x ∧ x ≤ q.1}
  apply assemble 𝒞 2 R
  rintro S ⟨C, hC, hc⟩
  by_cases hs : S.Nonempty
  · have block : ∃ b : Bool,
        (S.filter (fun p => p.2 = b)).Nonempty ∧
        ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
          p.2 = b → r.2 = b → p.1 ≤ q.1 → q.1 ≤ r.1 →
          q.2 = b := by
      obtain ⟨b, hb⟩ := h C hC
      by_cases he : (S.filter (fun p => p.2 = b)).Nonempty
      · refine ⟨b, he, ?_⟩
        intro p hp q hq r hr ep er hpq hqr
        have h₁ : p.1 ∈ C ↔ b = true := by
          rw [← ep]
          exact hc p hp
        have h₂ : r.1 ∈ C ↔ b = true := by
          rw [← er]
          exact hc r hr
        exact bool_ext_true
          ((hc q hq).symm.trans (hb _ _ _ hpq hqr h₁ h₂))
      · have hall (p : α × Bool) (hp : p ∈ S) : p.2 = (!b) := by
          apply bool_other
          intro e
          exact he ⟨p, Finset.mem_filter.mpr ⟨hp, e⟩⟩
        obtain ⟨p, hp⟩ := hs
        refine ⟨!b, ⟨p, Finset.mem_filter.mpr ⟨hp, hall p hp⟩⟩, ?_⟩
        intro _ _ q hq _ _ _ _ _ _
        exact hall q hq
    obtain ⟨b, hne, hblock⟩ := block
    let F := S.filter (fun p => p.2 = b)
    obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image F Prod.fst hne
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image F Prod.fst hne
    let T : Finset (α × Bool) := {l, r}
    have hTF : T ⊆ F := by
      intro p hp
      rcases Finset.mem_insert.mp hp with e | e
      · rw [e]
        exact hl
      · rw [Finset.mem_singleton.mp e]
        exact hr
    have hTS : T ⊆ S := by
      intro p hp
      exact (Finset.mem_filter.mp (hTF hp)).1
    have hlabel (p : α × Bool) (hp : p ∈ T) : p.2 = b :=
      (Finset.mem_filter.mp (hTF hp)).2
    have hlT : l ∈ T := by simp [T]
    have hrT : r ∈ T := by simp [T]
    have hcard : T.card ≤ 2 := by
      calc
        T.card ≤ ({r} : Finset (α × Bool)).card + 1 :=
          Finset.card_insert_le _ _
        _ = 2 := by rw [Finset.card_singleton]
    have hpos : (∃ p ∈ T, p.2 = true) ↔ b = true := by
      constructor
      · rintro ⟨p, hp, e⟩
        exact (hlabel p hp).symm.trans e
      · intro e
        exact ⟨l, hlT, (hlabel l hlT).trans e⟩
    refine ⟨T, hTS, hcard, ?_⟩
    intro x hx
    have hinside :
        (∃ p ∈ T, ∃ q ∈ T, p.1 ≤ x.1 ∧ x.1 ≤ q.1) ↔
          x.2 = b := by
      constructor
      · rintro ⟨p, hp, q, hq, hpx, hxq⟩
        exact hblock p (hTS hp) x hx q (hTS hq)
          (hlabel p hp) (hlabel q hq) hpx hxq
      · intro e
        have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hx, e⟩
        exact ⟨l, hlT, r, hrT, hmin x hxF, hmax x hxF⟩
    change ((∃ p ∈ T, p.2 = true) ↔
      (∃ p ∈ T, ∃ q ∈ T, p.1 ≤ x.1 ∧ x.1 ≤ q.1)) ↔ x.2 = true
    rw [hpos, hinside]
    have truth (u v : Bool) :
        ((u = true ↔ v = u) ↔ v = true) := by
      cases u <;> cases v <;> decide
    exact truth b x.2
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro p hp
    exact (hs ⟨p, hp⟩).elim

end Ordered

end SampleCompression
