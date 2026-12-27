# EFX Insertion Threshold to Gap/Mean Bridge

The insertion threshold used here is included in Solution.lean.md.

## 2. Exact Signatures, Direction Analysis, and Assumption Separation

### Predecessor Theorem (`DiscoMath.solution` / `DiscoMath.InsertionBridge.efx_insertion_threshold`)
Given `k n : ℕ`, `v : Fin k → Fin (n + 1) → ℝ`, `a : Fin (n + 1) → Fin k`,
- `hnonneg : ∀ i g, 0 ≤ v i g`
- `hold : fair n (fun i g => v i g.castSucc) (fun g => a g.castSucc)`
- `r := a (Fin.last n)`
- `total i j := ∑ h : Fin n, if a h.castSucc = j then v i h.castSucc else 0`

the predecessor gives:
```lean
fair (n + 1) v a ↔
  (∀ i : Fin k, i ≠ r → total i r ≤ total i i) ∧
  (∀ (i : Fin k) (g : Fin n), i ≠ r → a g.castSucc = r →
    v i (Fin.last n) ≤ v i g.castSucc + (total i i - total i r))
```
Direction breakdown in the predecessor proof:
- **Forward (`→`)**:
  1. Instantiating `fair (n + 1) v a` at `(i, r, Fin.last n)` (removing the new gift) yields `total i r ≤ total i i` for every `i ≠ r`.
  2. Instantiating `fair (n + 1) v a` at `(i, r, g.castSucc)` with `a g.castSucc = r` (removing an old item of `r`) yields `total i r + v i (Fin.last n) - v i g.castSucc ≤ total i i`, i.e., `v i (Fin.last n) ≤ v i g.castSucc + (total i i - total i r)`.
- **Backward (`←`)**:
  1. `i = j`: `sub_le_self` using `0 ≤ v i g`.
  2. `g = Fin.last n` (`i ≠ r`, `j = r`): uses `total i r ≤ total i i`.
  3. `g = h.castSucc` with `r = i` (`j ≠ r`): uses old EFX (`total i j - v i h.castSucc ≤ total i i`) plus `0 ≤ v i (Fin.last n)`.
  4. `g = h.castSucc` with `r ≠ i`, `r = j`: uses `v i (Fin.last n) ≤ v i h.castSucc + (total i i - total i r)`.
  5. `g = h.castSucc` with `r ≠ i`, `r ≠ j`: uses old EFX directly.

### Algebraic Equivalence & Bundle Alignment
With `bundle := Finset.univ.filter (fun g : Fin n => a g.castSucc = r)`, `count : ℝ := bundle.card`, `mean i := total i r / count`, and `gap i := mean i + (total i i - total i r) - v i (Fin.last n)`:
1. **Pure real identity (`mean_sub_gap_eq`, `threshold_iff_mean_sub_gap`, `item_threshold_iff_mean_sub_gap`)**:
   `mean i - gap i = v i (Fin.last n) - (total i i - total i r)`, so
   `v i (Fin.last n) ≤ v i g.castSucc + (total i i - total i r) ↔ mean i - gap i ≤ v i g.castSucc`.
   This equivalence requires no side hypotheses (`bundle.Nonempty`, `count ≠ 0`, and `0 ≤ v` are unused).
2. **Bundle membership and sum alignment (`mem_bundle_iff`, `total_recipient_eq_sum_bundle`)**:
   - `g ∈ bundle ↔ a g.castSucc = r`.
   - `total i r = ∑ g ∈ bundle, v i g.castSucc`, so `mean i = (∑ g ∈ bundle, v i g.castSucc) / (bundle.card : ℝ)` directly matches the finite-sum interface.
3. **Bridge theorem (`insertion_bridge_iff`)**:
   Assuming `hnonneg`, `hold`, and `hnoenvy : ∀ i, i ≠ r → total i r ≤ total i i` (and **without** assuming `bundle.Nonempty`):
   ```lean
   fair (n + 1) v a ↔ ∀ i, i ≠ r → ∀ g ∈ bundle, mean i - gap i ≤ v i g.castSucc
   ```
   **Exact handoff boundary**: `bundle.Nonempty` is strictly required downstream in the finite-sum lemma to upgrade `(∀ g ∈ bundle, mean i - gap i ≤ v i g.castSucc)` into `(0 ≤ gap i ∧ ∀ g ∈ bundle, mean i - gap i ≤ v i g.castSucc ∧ v i g.castSucc ≤ mean i + (count - 1) * gap i)` (and for the `gap i = 0` equality specialization).

### Necessity and Separation of the Two Side Hypotheses
1. **Empty old bundle (`¬ bundle.Nonempty`)**:
   - `fair_of_empty_bundle`: Under `hnonneg`, `hold`, `hnoenvy`, and `¬ bundle.Nonempty`, `fair (n + 1) v a` holds unconditionally with no cap on `v i (Fin.last n)` (the universal quantifier over `g ∈ bundle` is vacuous).
   - `empty_bundle_counterexample (M : ℝ) (hM : 0 < M)`: With `k = 2, n = 0`, `v _ _ = M`, `a _ = 0`, all target hypotheses except `bundle.Nonempty` hold, `fair 1 v a` holds for arbitrary `M > 0`, while `gap 1 = -M < 0`, falsifying `0 ≤ gap 1` and the target's RHS.
2. **Recipient already envied (`∃ i ≠ r, total i i < total i r`)**:
   - `not_fair_of_envied_recipient`: Under `hnonneg` and `hold`, any `i ≠ r` with `total i i < total i r` implies `¬ fair (n + 1) v a` regardless of the gift's value.
   - `envied_recipient_zero_gift_counterexample`: With `k = 2, n = 1`, `a _ = 0`, `v _ 0 = 1`, `v _ 1 = 0`, every hypothesis except no-envy holds (`0 ≤ v`, old EFX `fair 1`, `bundle.Nonempty` with `count = 1`), the gift has value `0` to all agents, `total 1 1 = 0 < 1 = total 1 r`, `gap 1 = 0`, so both the two-sided bounds AND the equality-case condition (`v i g.castSucc = mean i`) hold, yet `¬ fair 2 v a` (removing the zero-valued gift `Fin.last 1` leaves item `0` worth `1 > 0` to agent `1`).

## 3. Standalone Compiling Lean 4 File

Source filename: `InsertionBridge.lean`
SHA-256: `dcff95f7f057f0577f0c696389e1c24e09569b44e7313bec1d43708b0948bb9e`

```lean
import Mathlib
open scoped BigOperators

namespace DiscoMath.InsertionBridge

section Helpers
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

end Helpers

theorem efx_insertion_threshold :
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

theorem mean_sub_gap_eq (m surplus gift : ℝ) :
    m - (m + surplus - gift) = gift - surplus := by
  ring

theorem threshold_iff_mean_sub_gap (m surplus gift x : ℝ) :
    gift ≤ x + surplus ↔ m - (m + surplus - gift) ≤ x := by
  constructor <;> intro h <;> linarith

theorem mem_bundle_iff {k n : ℕ} (a : Fin (n + 1) → Fin k) (g : Fin n) :
    g ∈ Finset.univ.filter (fun h : Fin n => a h.castSucc = a (Fin.last n)) ↔
      a g.castSucc = a (Fin.last n) := by
  simp

theorem total_recipient_eq_sum_bundle {k n : ℕ}
    (v : Fin k → Fin (n + 1) → ℝ) (a : Fin (n + 1) → Fin k) (i : Fin k) :
    (∑ h : Fin n, if a h.castSucc = a (Fin.last n) then v i h.castSucc else 0) =
      ∑ g ∈ Finset.univ.filter (fun h : Fin n => a h.castSucc = a (Fin.last n)),
        v i g.castSucc :=
  (sum_filter_univ (fun h : Fin n => a h.castSucc = a (Fin.last n))
    (fun h => v i h.castSucc)).symm

theorem item_threshold_iff_mean_sub_gap {k n : ℕ}
    (v : Fin k → Fin (n + 1) → ℝ) (a : Fin (n + 1) → Fin k)
    (i : Fin k) (g : Fin n) :
    let r := a (Fin.last n)
    let total := fun i j : Fin k => ∑ h : Fin n, if a h.castSucc = j then v i h.castSucc else 0
    let bundle := Finset.univ.filter (fun h : Fin n => a h.castSucc = r)
    let count : ℝ := bundle.card
    let mean := fun i => total i r / count
    let gap := fun i => mean i + (total i i - total i r) - v i (Fin.last n)
    v i (Fin.last n) ≤ v i g.castSucc + (total i i - total i r) ↔
      mean i - gap i ≤ v i g.castSucc := by
  intro r total bundle count mean gap
  exact threshold_iff_mean_sub_gap (mean i) (total i i - total i r)
    (v i (Fin.last n)) (v i g.castSucc)

theorem insertion_bridge_iff :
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
  (∀ i, i ≠ r → total i r ≤ total i i) →
  (fair (n + 1) v a ↔
    ∀ i, i ≠ r → ∀ g ∈ bundle, mean i - gap i ≤ v i g.castSucc) := by
  intro k n fair v a hnonneg hold r total bundle count mean gap hnoenvy
  have hth := efx_insertion_threshold k n v a hnonneg hold
  refine Iff.trans hth ?_
  constructor
  · rintro ⟨_, hbound⟩ i hi g hg
    have hg' : a g.castSucc = r := (mem_bundle_iff a g).mp hg
    exact (item_threshold_iff_mean_sub_gap v a i g).mp (hbound i g hi hg')
  · intro hlow
    refine ⟨hnoenvy, ?_⟩
    intro i g hi hg
    have hg' : g ∈ bundle := (mem_bundle_iff a g).mpr hg
    exact (item_threshold_iff_mean_sub_gap v a i g).mpr (hlow i hi g hg')

theorem fair_of_empty_bundle :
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
  ¬ bundle.Nonempty →
  (∀ i, i ≠ r → total i r ≤ total i i) →
  fair (n + 1) v a := by
  intro k n fair v a hnonneg hold r total bundle hempty hnoenvy
  refine (insertion_bridge_iff k n v a hnonneg hold hnoenvy).mpr ?_
  intro i _ g hg
  exact False.elim (hempty ⟨g, hg⟩)

theorem empty_bundle_counterexample (M : ℝ) (hM : 0 < M) :
  let k := 2
  let n := 0
  let fair := fun (m : ℕ) (v : Fin k → Fin m → ℝ) (a : Fin m → Fin k) =>
    ∀ (i j : Fin k) (g : Fin m), a g = j →
      (∑ h ∈ (Finset.univ.filter (fun h => a h = j)).erase g, v i h) ≤
        ∑ h ∈ Finset.univ.filter (fun h => a h = i), v i h
  let v : Fin k → Fin (n + 1) → ℝ := fun _ _ => M
  let a : Fin (n + 1) → Fin k := fun _ => 0
  let r := a (Fin.last n)
  let total := fun i j : Fin k => ∑ h : Fin n, if a h.castSucc = j then v i h.castSucc else 0
  let bundle := Finset.univ.filter (fun g : Fin n => a g.castSucc = r)
  let count : ℝ := bundle.card
  let mean := fun i => total i r / count
  let gap := fun i => mean i + (total i i - total i r) - v i (Fin.last n)
  (∀ i g, 0 ≤ v i g) ∧
  fair n (fun i g => v i g.castSucc) (fun g => a g.castSucc) ∧
  ¬ bundle.Nonempty ∧
  (∀ i, i ≠ r → total i r ≤ total i i) ∧
  fair (n + 1) v a ∧
  v 1 (Fin.last n) = M ∧
  gap 1 < 0 ∧
  ¬ (∀ i, i ≠ r → 0 ≤ gap i ∧ ∀ g ∈ bundle,
      mean i - gap i ≤ v i g.castSucc ∧
      v i g.castSucc ≤ mean i + (count - 1) * gap i) := by
  intro k n fair v a r total bundle count mean gap
  have hnonneg : ∀ i g, 0 ≤ v i g := fun _ _ => le_of_lt hM
  have hold : fair n (fun i g => v i g.castSucc) (fun g => a g.castSucc) := by
    intro _ _ g
    exact Fin.elim0 g
  have hempty : ¬ bundle.Nonempty := by
    rintro ⟨g, _⟩
    exact Fin.elim0 g
  have hnoenvy : ∀ i, i ≠ r → total i r ≤ total i i := by
    intro i _
    simp [total, n]
  have hfair : fair (n + 1) v a :=
    fair_of_empty_bundle k n v a hnonneg hold hempty hnoenvy
  have hgap1 : gap 1 = -M := by
    simp [gap, mean, total, count, bundle, v, n]
  have hgap_neg : gap 1 < 0 := by linarith
  have hrhs_false :
      ¬ (∀ i, i ≠ r → 0 ≤ gap i ∧ ∀ g ∈ bundle,
          mean i - gap i ≤ v i g.castSucc ∧
          v i g.castSucc ≤ mean i + (count - 1) * gap i) := by
    intro h
    have h1 : (1 : Fin 2) ≠ r := by decide
    have h0le : 0 ≤ gap 1 := (h 1 h1).1
    linarith
  exact ⟨hnonneg, hold, hempty, hnoenvy, hfair, rfl, hgap_neg, hrhs_false⟩

theorem not_fair_of_envied_recipient :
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
  (∃ i : Fin k, i ≠ r ∧ total i i < total i r) →
  ¬ fair (n + 1) v a := by
  intro k n fair v a hnonneg hold r total ⟨i, hi, hlt⟩ hfair
  have hle : total i r ≤ total i i :=
    ((efx_insertion_threshold k n v a hnonneg hold).mp hfair).1 i hi
  linarith

theorem envied_recipient_zero_gift_counterexample :
  let k := 2
  let n := 1
  let fair := fun (m : ℕ) (v : Fin k → Fin m → ℝ) (a : Fin m → Fin k) =>
    ∀ (i j : Fin k) (g : Fin m), a g = j →
      (∑ h ∈ (Finset.univ.filter (fun h => a h = j)).erase g, v i h) ≤
        ∑ h ∈ Finset.univ.filter (fun h => a h = i), v i h
  let v : Fin k → Fin (n + 1) → ℝ := fun _ g => if g = 0 then 1 else 0
  let a : Fin (n + 1) → Fin k := fun _ => 0
  let r := a (Fin.last n)
  let total := fun i j : Fin k => ∑ h : Fin n, if a h.castSucc = j then v i h.castSucc else 0
  let bundle := Finset.univ.filter (fun g : Fin n => a g.castSucc = r)
  let count : ℝ := bundle.card
  let mean := fun i => total i r / count
  let gap := fun i => mean i + (total i i - total i r) - v i (Fin.last n)
  (∀ i g, 0 ≤ v i g) ∧
  fair n (fun i g => v i g.castSucc) (fun g => a g.castSucc) ∧
  bundle.Nonempty ∧
  (∀ i, v i (Fin.last n) = 0) ∧
  (total 1 1 < total 1 r) ∧
  (∀ i, i ≠ r → gap i = 0) ∧
  (∀ i, i ≠ r → 0 ≤ gap i ∧ ∀ g ∈ bundle,
      mean i - gap i ≤ v i g.castSucc ∧
      v i g.castSucc ≤ mean i + (count - 1) * gap i) ∧
  (∀ i, i ≠ r → ∀ g ∈ bundle, v i g.castSucc = mean i) ∧
  ¬ fair (n + 1) v a := by
  intro k n fair v a r total bundle count mean gap
  have hnonneg : ∀ i g, 0 ≤ v i g := by
    intro i g
    dsimp only [v]
    split_ifs <;> norm_num
  have hold : fair n (fun i g => v i g.castSucc) (fun g => a g.castSucc) := by
    intro i j g hg
    have hcard : (Finset.univ.filter (fun h : Fin 1 => a h.castSucc = j)).erase g = ∅ := by
      ext h
      simp [Fin.eq_zero h, Fin.eq_zero g]
    rw [hcard, Finset.sum_empty]
    exact Finset.sum_nonneg (fun h _ => hnonneg i h.castSucc)
  have hne : bundle.Nonempty := by
    refine ⟨0, ?_⟩
    simp [bundle, a, r]
  have hgift0 : ∀ i, v i (Fin.last n) = 0 := by
    intro i
    simp [v, n]
  have htot1r : total 1 r = 1 := by
    simp [total, a, r, v, n]
  have htot11 : total 1 1 = 0 := by
    simp [total, a, v, n]
  have henvy : total 1 1 < total 1 r := by linarith
  have hcount : count = 1 := by
    have hb : bundle = Finset.univ := by
      ext g
      simp [bundle, a, r]
    simp [count, hb, n]
  have hmean1 : mean 1 = 1 := by
    simp [mean, htot1r, hcount]
  have hgap1 : gap 1 = 0 := by
    simp [gap, hmean1, htot11, htot1r, hgift0 1]
  have hi_eq_1 : ∀ i : Fin 2, i ≠ r → i = 1 := by
    intro i hi
    fin_cases i
    · exfalso; exact hi rfl
    · rfl
  have hgap_zero : ∀ i, i ≠ r → gap i = 0 := by
    intro i hi
    rw [hi_eq_1 i hi]
    exact hgap1
  have heq_mean : ∀ i, i ≠ r → ∀ g ∈ bundle, v i g.castSucc = mean i := by
    intro i hi g _
    rw [hi_eq_1 i hi, hmean1, Fin.eq_zero g]
    simp [v]
  have hbounds : ∀ i, i ≠ r → 0 ≤ gap i ∧ ∀ g ∈ bundle,
      mean i - gap i ≤ v i g.castSucc ∧
      v i g.castSucc ≤ mean i + (count - 1) * gap i := by
    intro i hi
    refine ⟨by rw [hgap_zero i hi], fun g hg => ?_⟩
    rw [hgap_zero i hi, heq_mean i hi g hg]
    constructor <;> linarith
  have hnotfair : ¬ fair (n + 1) v a :=
    not_fair_of_envied_recipient k n v a hnonneg hold ⟨1, by decide, henvy⟩
  exact ⟨hnonneg, hold, hne, hgift0, henvy, hgap_zero, hbounds, heq_mean, hnotfair⟩

end DiscoMath.InsertionBridge
```

## 4. Exact Compiler & Axiom Check Output

Executed from `.`:
```text
$ lake env lean InsertionBridge.lean && echo "EXIT_CODE=$?"
EXIT_CODE=0
```
Axiom verification (`lake env lean --stdin` appending `#print axioms` for every theorem):
```text
'DiscoMath.InsertionBridge.efx_insertion_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.threshold_iff_mean_sub_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.item_threshold_iff_mean_sub_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.mem_bundle_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.total_recipient_eq_sum_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.insertion_bridge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.fair_of_empty_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.empty_bundle_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.not_fair_of_envied_recipient' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscoMath.InsertionBridge.envied_recipient_zero_gift_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
Zero errors, zero warnings, zero `sorry`s; only standard axioms `[propext, Classical.choice, Quot.sound]`.
