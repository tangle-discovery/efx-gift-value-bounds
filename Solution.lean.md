# Solution (`math-efx-price-stability`)

## Lean 4 Proof (`DiscoMath.solution`)

```lean
import Mathlib
open scoped BigOperators
namespace DiscoMath

section helpers
variable {ι : Type*} [DecidableEq ι]

theorem sum_erase_add (s : Finset ι) (a : ι) (ha : a ∈ s) (f : ι → ℝ) :
    (∑ x ∈ s.erase a, f x) + f a = ∑ x ∈ s, f x := by
  have h1 : ∑ x ∈ s, f x = ∑ x ∈ insert a (s.erase a), f x := by
    rw [Finset.insert_erase ha]
  rw [h1, Finset.sum_insert (fun h => (Finset.mem_erase.1 h).1 rfl)]
  ring

variable {m : ℕ}

theorem sum_filter_univ (p : Fin m → Prop) [DecidablePred p] (f : Fin m → ℝ) :
    ∑ h ∈ Finset.univ.filter p, f h = ∑ h : Fin m, if p h then f h else 0 :=
  Finset.sum_filter p f

theorem sum_filter_erase_univ (p : Fin m → Prop) [DecidablePred p]
    (f : Fin m → ℝ) (g : Fin m) (hg : p g) :
    ∑ h ∈ (Finset.univ.filter p).erase g, f h =
      (∑ h : Fin m, if p h then f h else 0) - f g := by
  have hgm : g ∈ Finset.univ.filter p :=
    Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩
  have h1 : (∑ h ∈ (Finset.univ.filter p).erase g, f h) + f g =
      ∑ h ∈ Finset.univ.filter p, f h := sum_erase_add _ g hgm f
  rw [sum_filter_univ p f] at h1
  linarith
end helpers

theorem efx_good_threshold :
  ∀ k n : ℕ,
  let fair := fun (m : ℕ) (v : Fin k → Fin m → ℝ) (a : Fin m → Fin k) =>
    ∀ (i j : Fin k) (g : Fin m), a g = j →
      (∑ h ∈ (Finset.univ.filter (fun h => a h = j)).erase g, v i h) ≤
        ∑ h ∈ Finset.univ.filter (fun h => a h = i), v i h
  ∀ (v : Fin k → Fin (n + 1) → ℝ) (a : Fin (n + 1) → Fin k),
  (∀ i g, 0 ≤ v i g) →
  fair n (fun i g => v i g.castSucc) (fun g => a g.castSucc) →
  let r := a (Fin.last n)
  let total := fun i j : Fin k => ∑ h : Fin n, if a h.castSucc = j then v i h.castSucc else 0
  fair (n + 1) v a ↔
    (∀ i : Fin k, i ≠ r → total i r ≤ total i i) ∧
    (∀ (i : Fin k) (g : Fin n), i ≠ r → a g.castSucc = r →
      v i (Fin.last n) ≤ v i g.castSucc + (total i i - total i r)) := by
  intro k n fair v a nonneg old r total
  have augmented : ∀ i j : Fin k,
      (∑ h ∈ Finset.univ.filter (fun h => a h = j), v i h) =
        total i j + if r = j then v i (Fin.last n) else 0 := by
    intro i j
    rw [sum_filter_univ, Fin.sum_univ_castSucc]
  have deletion : ∀ (i j : Fin k) (g : Fin (n + 1)), a g = j →
      (∑ h ∈ (Finset.univ.filter (fun h => a h = j)).erase g, v i h) =
        total i j + (if r = j then v i (Fin.last n) else 0) - v i g := by
    intro i j g hg
    have mem : g ∈ Finset.univ.filter (fun h => a h = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
    have step := sum_erase_add _ g mem (v i)
    rw [augmented] at step
    linarith
  have preserved : ∀ (i j : Fin k) (g : Fin n), a g.castSucc = j →
      total i j - v i g.castSucc ≤ total i i := by
    intro i j g hg
    have step := old i j g hg
    rw [sum_filter_erase_univ _ _ g hg, sum_filter_univ] at step
    exact step
  constructor
  · intro full
    constructor
    · intro i hi
      have h := full i r (Fin.last n) rfl
      rw [deletion i r (Fin.last n) rfl, augmented i i] at h
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hi)] at h
      linarith
    · intro i g hi hg
      have h := full i r g.castSucc hg
      rw [deletion i r g.castSucc hg, augmented i i] at h
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hi)] at h
      linarith
  · rintro ⟨best, bound⟩ i j g hg
    rw [deletion i j g hg, augmented i i]
    by_cases self : i = j
    · subst self
      exact sub_le_self _ (nonneg _ g)
    revert hg
    refine Fin.lastCases ?_ (fun h => ?_) g
    · intro e
      have rj : r = j := e
      rw [← rj] at self ⊢
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm self)]
      linarith [best i self]
    · intro e
      by_cases hit : r = i
      · rw [ite_eq_left hit]
        have rj : r ≠ j := by rw [hit]; exact self
        rw [ite_eq_right rj]
        linarith [preserved i j h e, nonneg i (Fin.last n)]
      · rw [ite_eq_right hit]
        by_cases rj : r = j
        · rw [← rj] at e ⊢
          rw [ite_eq_left rfl]
          linarith [bound i h (Ne.symm hit) e]
        · rw [ite_eq_right rj]
          linarith [preserved i j h e]

lemma sum_sub_mean_eq_zero {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    let count : ℝ := s.card
    let mean : ℝ := (∑ g ∈ s, f g) / count
    ∑ g ∈ s, (f g - mean) = 0 := by
  intro count mean
  have hcount : count ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change (∑ g ∈ s, f g) - count * ((∑ g ∈ s, f g) / count) = 0
  rw [mul_div_cancel₀ _ hcount, sub_self]

lemma sum_slack_eq {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (δ : ℝ) :
    let count : ℝ := s.card
    let mean : ℝ := (∑ g ∈ s, f g) / count
    ∑ g ∈ s, (f g - (mean - δ)) = count * δ := by
  intro count mean
  have hzero : ∑ g ∈ s, (f g - mean) = 0 := sum_sub_mean_eq_zero s hs f
  have hrew : ∀ g ∈ s, f g - (mean - δ) = (f g - mean) + δ := fun g _ => by ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, hzero, zero_add, Finset.sum_const,
    nsmul_eq_mul]

theorem lower_iff_two_sided {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (δ : ℝ) :
    let count : ℝ := s.card
    let mean : ℝ := (∑ g ∈ s, f g) / count
    (∀ g ∈ s, mean - δ ≤ f g) ↔
      (0 ≤ δ ∧ ∀ g ∈ s, mean - δ ≤ f g ∧ f g ≤ mean + (count - 1) * δ) := by
  intro count mean
  constructor
  · intro hlow
    have hcount_pos : 0 < count := Nat.cast_pos.mpr hs.card_pos
    have hslack_nonneg : ∀ g ∈ s, 0 ≤ f g - (mean - δ) := fun g hg =>
      sub_nonneg.mpr (hlow g hg)
    have hslack_sum : ∑ g ∈ s, (f g - (mean - δ)) = count * δ :=
      sum_slack_eq s hs f δ
    have hδ : 0 ≤ δ := by
      have hsum_nonneg : 0 ≤ count * δ := by
        rw [← hslack_sum]
        exact Finset.sum_nonneg hslack_nonneg
      exact nonneg_of_mul_nonneg_right hsum_nonneg hcount_pos
    refine ⟨hδ, fun g hg => ⟨hlow g hg, ?_⟩⟩
    have hle : f g - (mean - δ) ≤ count * δ := by
      rw [← hslack_sum]
      exact Finset.single_le_sum hslack_nonneg hg
    linarith
  · rintro ⟨_, h⟩ g hg
    exact (h g hg).1

theorem solution :
  ∀ k n : ℕ,
  let fair := fun (m : ℕ) (v : Fin k → Fin m → ℝ) (a : Fin m → Fin k) =>
    ∀ (i j : Fin k) (g : Fin m), a g = j →
      (∑ h ∈ (Finset.univ.filter (fun h => a h = j)).erase g, v i h) ≤
        ∑ h ∈ Finset.univ.filter (fun h => a h = i), v i h
  ∀ (v : Fin k → Fin (n + 1) → ℝ) (a : Fin (n + 1) → Fin k),
  (∀ i g, 0 ≤ v i g) →
  fair n (fun i g => v i g.castSucc) (fun g => a g.castSucc) →
  let r := a (Fin.last n)
  let total := fun i j : Fin k => ∑ h : Fin n, if a h.castSucc = j then v i h.castSucc else 0
  let bundle := Finset.univ.filter (fun g : Fin n => a g.castSucc = r)
  let count : ℝ := bundle.card
  let mean := fun i => total i r / count
  let gap := fun i => mean i + (total i i - total i r) - v i (Fin.last n)
  bundle.Nonempty →
  (∀ i, i ≠ r → total i r ≤ total i i) →
  (fair (n + 1) v a ↔
    ∀ i, i ≠ r → 0 ≤ gap i ∧ ∀ g ∈ bundle,
      mean i - gap i ≤ v i g.castSucc ∧
      v i g.castSucc ≤ mean i + (count - 1) * gap i) ∧
  ((∀ i, i ≠ r → gap i = 0) →
    (fair (n + 1) v a ↔ ∀ i, i ≠ r → ∀ g ∈ bundle, v i g.castSucc = mean i)) := by
  intro k n fair v a hnonneg hold r total bundle count mean gap hnonempty hnoenvy
  have hthresh := efx_good_threshold k n v a hnonneg hold
  have hlow : fair (n + 1) v a ↔
      ∀ i, i ≠ r → ∀ g ∈ bundle, mean i - gap i ≤ v i g.castSucc := by
    refine hthresh.trans ?_
    constructor
    · rintro ⟨_, hbound⟩ i hi g hg
      have hmem : a g.castSucc = r := (Finset.mem_filter.mp hg).2
      have hb := hbound i g hi hmem
      dsimp only [gap]
      linarith
    · intro h
      refine ⟨hnoenvy, fun i g hi hmem => ?_⟩
      have hg : g ∈ bundle := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hmem⟩
      have hb := h i hi g hg
      dsimp only [gap] at hb
      linarith
  have hmain : fair (n + 1) v a ↔
      ∀ i, i ≠ r → 0 ≤ gap i ∧ ∀ g ∈ bundle,
        mean i - gap i ≤ v i g.castSucc ∧
        v i g.castSucc ≤ mean i + (count - 1) * gap i := by
    rw [hlow]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    have hsum : (∑ g ∈ bundle, v i g.castSucc) = total i r :=
      sum_filter_univ (fun g : Fin n => a g.castSucc = r) (fun g => v i g.castSucc)
    have htw := lower_iff_two_sided bundle hnonempty (fun g => v i g.castSucc) (gap i)
    dsimp only at htw
    rw [hsum] at htw
    exact htw
  refine ⟨hmain, fun hgap => ?_⟩
  rw [hmain]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  have hgi : gap i = 0 := hgap i hi
  rw [hgi]
  simp only [le_refl, true_and, sub_zero, mul_zero, add_zero]
  refine forall_congr' fun g => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨hl, hu⟩ => le_antisymm hu hl, fun heq => ⟨heq.ge, heq.le⟩⟩

end DiscoMath
```

## Verification & Predecessor Provenance

- **File SHA-256 (`Solution.lean`):** `6dbd13a848e605e694ecb5f1f5c789b75f567c4c73bfa85a72ad7c6a1aa93540`
- **Compiler checks (under `.`, Lean 4.34.0):**
  - `lake env lean Solution.lean`: exit `0` (empty stdout/stderr)
  - `lake env lean -DwarningAsError=true Solution.lean`: exit `0`
  - `lake env lean -DwarningAsError=true -Dlinter.unusedVariables=true Solution.lean`: exit `0`
  - Exact frozen statement definitional equality check (`example : <original theorem statement> := DiscoMath.solution`): exit `0`
- **Axiom check (`#print axioms DiscoMath.solution`):**
  - `'DiscoMath.solution' depends on axioms: [propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero extra axioms)
- **Verified Predecessor Dependency:**
  - The earlier insertion theorem is included in the proof block above.
  - The earlier proof is identified by the source digest `b9cd6cd4c56db0654265a566f0dc3b3e18d35005d654c2cc48a0871eb44299af`.
  - Predecessor declaration: `DiscoMath.solution` (`solutionExportSha256`: `25fb5864fd81d1b565d703e79daf573e32f31e04357b5dc89fc00b4838ba94d7`)
  - Reused in `Solution.lean` as: `DiscoMath.efx_good_threshold` (lines 33–106), along with helpers `DiscoMath.sum_erase_add`, `DiscoMath.sum_filter_univ`, `DiscoMath.sum_filter_erase_univ`
  - Application line inside `DiscoMath.solution`: line 179 — `have hthresh := efx_good_threshold k n v a hnonneg hold`
- **Finite-Sum Two-Sided Stability Lemma:**
  - Page: `finite-sum-lemma.md` (`sum_sub_mean_eq_zero`, `sum_slack_eq`, `lower_iff_two_sided`), applied at line 203 via `have htw := lower_iff_two_sided bundle hnonempty (fun g => v i g.castSucc) (gap i)`
