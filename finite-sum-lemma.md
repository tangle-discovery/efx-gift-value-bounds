# Finite-Sum Two-Sided Stability Estimate (Lean 4 / Mathlib)

## Mathematical Method: Nonnegative Slack / $\ell_1$-Simplex Formulation

For any finite set $s : \mathrm{Finset}\ \alpha$ with $s.\mathrm{Nonempty}$, any $f : \alpha \to \mathbb{R}$, $\mathrm{count} := |s| \in \mathbb{R}_{>0}$, $\mathrm{mean} := (\sum_{g \in s} f(g)) / \mathrm{count}$, and any $\delta \in \mathbb{R}$, define the shifted slack
$$e(g) := f(g) - (\mathrm{mean} - \delta) = (f(g) - \mathrm{mean}) + \delta.$$

1. **Zero-sum centering (`sum_sub_mean_eq_zero`)**: Because $\mathrm{count} > 0$, $\mathrm{count} \cdot \mathrm{mean} = \sum_{g \in s} f(g)$, hence $\sum_{g \in s} (f(g) - \mathrm{mean}) = 0$.
2. **Exact slack mass (`sum_slack_eq`)**: Summing $e(g)$ over $s$ yields $\sum_{g \in s} e(g) = \mathrm{count} \cdot \delta$.
3. **Simplex domination (`lower_iff_two_sided`)**: The uniform lower bound $\forall g \in s,\ \mathrm{mean} - \delta \le f(g)$ is equivalent to $e(g) \ge 0$ for all $g \in s$. Under nonnegativity:
   - Total slack is nonnegative: $0 \le \sum_{g \in s} e(g) = \mathrm{count} \cdot \delta$, and since $\mathrm{count} > 0$, $0 \le \delta$.
   - Each single slack coordinate is dominated by the full sum (`Finset.single_le_sum`): for all $g \in s$,
     $$f(g) - (\mathrm{mean} - \delta) = e(g) \le \sum_{h \in s} e(h) = \mathrm{count} \cdot \delta \implies f(g) \le \mathrm{mean} + (\mathrm{count} - 1)\delta.$$
   - Notably, using `Finset.single_le_sum` on the nonnegative slack requires **no `DecidableEq α` assumption** and **no case split between $|s| = 1$ and $|s| \ge 2$** (avoiding `Finset.erase` and division by $\mathrm{count} - 1$).
4. **Equality specialization (`lower_eq_zero_iff`)**: Specializing `lower_iff_two_sided` at $\delta = 0$ pinches every $f(g)$ to $[\mathrm{mean}, \mathrm{mean}]$, giving $(\forall g \in s,\ \mathrm{mean} \le f(g)) \iff (\forall g \in s,\ f(g) = \mathrm{mean})$.
5. **Necessity of `s.Nonempty` & Sharpness**:
   - If $s = \emptyset$, the lower bound $\forall g \in s,\ \mathrm{mean} - \delta \le f(g)$ is vacuously true while $0 \le \delta$ fails for $\delta < 0$.
   - For any $\delta \ge 0$ and $g_0 \in s$, the simplex vertex $e(g_0) = |s|\delta$ and $e(g) = 0$ ($g \neq g_0$) realizes both endpoints simultaneously: $f(g_0) = \mathrm{mean} + (|s| - 1)\delta$ and $f(g) = \mathrm{mean} - \delta$ for $g \in s \setminus \{g_0\}$.
6. **EFX Filtered-Sum Bridge (`sum_filter_castSucc`, `lower_iff_two_sided_of_sum_eq`, `lower_eq_zero_iff_of_sum_eq`)**: Connects the filtered bundle sum over `Fin n` to `total i r := ∑ h : Fin n, if a h.castSucc = r then v i h.castSucc else 0` via `Finset.sum_filter`, allowing direct one-line application to the target theorem's `let`-bindings.

## Status Summary

- **Proved & machine-checked (Lean 4.34.0 + Mathlib at `.`)**: `sum_sub_mean_eq_zero`, `sum_slack_eq`, `lower_iff_two_sided`, `lower_eq_zero_iff`, `sum_filter_castSucc`, `lower_iff_two_sided_of_sum_eq`, `lower_eq_zero_iff_of_sum_eq`.
- **Unresolved downstream obligations (out of scope for this page)**: EFX allocation equivalence reducing `fair (n + 1) v a` to the per-agent lower bound `∀ g ∈ bundle, mean i - gap i ≤ v i g.castSucc`, and assembly into `Solution.lean.md`.

## Complete Compiling Lean 4 Code

Source filename: `FiniteSumLemma.lean`

```lean
import Mathlib

open scoped BigOperators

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

theorem lower_eq_zero_iff {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) :
    let count : ℝ := s.card
    let mean : ℝ := (∑ g ∈ s, f g) / count
    (∀ g ∈ s, mean ≤ f g) ↔ (∀ g ∈ s, f g = mean) := by
  intro count mean
  have h := lower_iff_two_sided s hs f 0
  simp only [sub_zero, mul_zero, add_zero, le_refl, true_and] at h
  refine h.trans ⟨fun htwo g hg => ?_, fun heq g hg => ?_⟩
  · exact le_antisymm (htwo g hg).2 (htwo g hg).1
  · exact ⟨(heq g hg).ge, (heq g hg).le⟩

lemma sum_filter_castSucc {k n : ℕ} (v : Fin k → Fin (n + 1) → ℝ)
    (a : Fin (n + 1) → Fin k) (i r : Fin k) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin n => a g.castSucc = r), v i g.castSucc =
      ∑ h : Fin n, if a h.castSucc = r then v i h.castSucc else 0 := by
  exact Finset.sum_filter (s := (Finset.univ : Finset (Fin n)))
    (p := fun g : Fin n => a g.castSucc = r)
    (f := fun g : Fin n => v i g.castSucc)

theorem lower_iff_two_sided_of_sum_eq {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) {tot : ℝ} (htot : ∑ g ∈ s, f g = tot) (δ : ℝ) :
    let count : ℝ := s.card
    let mean : ℝ := tot / count
    (∀ g ∈ s, mean - δ ≤ f g) ↔
      (0 ≤ δ ∧ ∀ g ∈ s, mean - δ ≤ f g ∧ f g ≤ mean + (count - 1) * δ) := by
  subst htot
  exact lower_iff_two_sided s hs f δ

theorem lower_eq_zero_iff_of_sum_eq {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) {tot : ℝ} (htot : ∑ g ∈ s, f g = tot) :
    let count : ℝ := s.card
    let mean : ℝ := tot / count
    (∀ g ∈ s, mean ≤ f g) ↔ (∀ g ∈ s, f g = mean) := by
  subst htot
  exact lower_eq_zero_iff s hs f
```

## Verification Commands & Verbatim Output

Toolchain (`./lean-toolchain`): `leanprover/lean4:v4.34.0`

### 1. Clean Compilation (Zero Errors, Zero Warnings)

Working directory: `.`

Command:
```bash
lake env lean FiniteSumLemma.lean && echo "CLEAN_EXIT=$?"
```

Verbatim output:
```text
CLEAN_EXIT=0
```

### 2. Strict Linter & Warning-as-Error Check

Working directory: `.`

Command:
```bash
lake env lean -DwarningAsError=true -Dlinter.unusedVariables=true FiniteSumLemma.lean && echo "STRICT_EXIT=$?"
```

Verbatim output:
```text
STRICT_EXIT=0
```

### 3. Axiom Audit (`#print axioms`)

Working directory: `.`

Command:
```bash
{ cat FiniteSumLemma.lean; printf '\n#print axioms sum_sub_mean_eq_zero\n#print axioms sum_slack_eq\n#print axioms lower_iff_two_sided\n#print axioms lower_eq_zero_iff\n#print axioms sum_filter_castSucc\n#print axioms lower_iff_two_sided_of_sum_eq\n#print axioms lower_eq_zero_iff_of_sum_eq\n'; } | lake env lean --stdin && echo "AXIOMS_EXIT=$?"
```

Verbatim output:
```text
'sum_sub_mean_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'sum_slack_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'lower_iff_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
'lower_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'sum_filter_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound]
'lower_iff_two_sided_of_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'lower_eq_zero_iff_of_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
AXIOMS_EXIT=0
```
