/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import FormalConjecturesUtil

/-!
# Erdős Problem 1148

*References:*
- [erdosproblems.com/1148](https://www.erdosproblems.com/1148)
- [Ch26] P. Chojecki, [Bounded Representations by $x^2 + y^2 - z^2$](https://www.ulam.ai/research/erdos1148-full.pdf) (2026)
- [Va99] Various, Some of Paul's favorite problems. Booklet produced for the conference "Paul Erdős
  and his mathematics", Budapest, July 1999 (1999).
-/

open Filter

namespace Erdos1148

/--
A natural number $n$ which can be written as $n$ if $n = x^2 + y^2 - z^2$ with $\max(x^2, y^2, z^2)
\leq n$.
-/
def Erdos1148Prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧ x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n

/--
Can every large integer $n$ be written as $n=x^2+y^2-z^2$ with $\max(x^2,y^2,z^2)\leq n$?

This was proved affirmatively by Chojecki [Ch26], using a Duke-type equidistribution theorem.
A Lean formalisation of the reduction (conditional on a Duke-type equidistribution theorem) exists;
see the [forum discussion](https://www.erdosproblems.com/forum/thread/1148#post-4849).
-/
@[category research solved, AMS 11]
theorem erdos_1148 : answer(True) ↔ ∀ᶠ n in atTop, Erdos1148Prop n := by
  sorry

/--
The largest integer known which cannot be written this way is $6563$.
-/
private instance (n : ℕ) : Decidable (Erdos1148Prop n) :=
  decidable_of_iff
    (∃ x ∈ Finset.range (Nat.sqrt n + 1), ∃ y ∈ Finset.range (Nat.sqrt n + 1),
      ∃ z ∈ Finset.range (Nat.sqrt n + 1),
      n = x ^ 2 + y ^ 2 - z ^ 2 ∧ x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n)
    (by
      constructor
      · rintro ⟨x, -, y, -, z, -, h⟩; exact ⟨x, y, z, h⟩
      · rintro ⟨x, y, z, h1, h2, h3, h4⟩
        refine ⟨x, Finset.mem_range.mpr ?_, y, Finset.mem_range.mpr ?_,
                z, Finset.mem_range.mpr ?_, h1, h2, h3, h4⟩
        all_goals (simp only [Nat.lt_succ_iff]; exact Nat.le_sqrt'.mpr ‹_›))

/--
The integer $6563$ cannot be written as $x^2 + y^2 - z^2$ with $\max(x^2, y^2, z^2) \leq 6563$.
-/
@[category textbook, AMS 11]
theorem erdos_1148.variants.lower_bound : ¬ Erdos1148Prop 6563 := by
  decide +native

/--
The weaker property: $n = x^2 + y^2 - z^2$ such that $\max(x^2, y^2, z^2) \leq n + 2\sqrt{n}$.
-/
def erdos_1148_weaker_prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n

/--
[Va99] reports this is 'obvious' if we replace $\leq n$ with $\leq n+2\sqrt{n}$.
Proof sketch: Set $m=⌊sqrt n⌋$ and $r=n-m^2$; handle $r=0$ trivially.
              Use $(m,k+1,k)$ if $r=2k+1$, and $(m+1,m-q,m-q+1)$ if $r=2q>0$.
-/
@[category research solved, AMS 11]
theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n := by
  intro n
  let m := Nat.sqrt n
  have hm : m ^ 2 ≤ n := Nat.sqrt_le' n
  have hn : n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hmR : (m : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hm)
  have sq_le {a : ℕ} (ha : a ^ 2 ≤ n) :
      (a ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n := by
    calc
      (a : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast ha
      _ ≤ n + 2 * Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
  by_cases hs : m ^ 2 = n
  · refine ⟨m, 0, 0, by omega, sq_le hm, sq_le ?_, sq_le ?_⟩ <;> simp
  have hmlt : m ^ 2 < n := lt_of_le_of_ne hm hs
  let r := n - m ^ 2
  have hr : n = m ^ 2 + r := by omega
  have hrpos : 0 < r := by omega
  have hrlt : r < 2 * m + 1 := by nlinarith
  by_cases hodd : r % 2 = 1
  · let k := r / 2
    have hrk : r = 2 * k + 1 := by dsimp [k]; omega
    have hk : k + 1 ≤ m := by omega
    refine ⟨m, k + 1, k, ?_, ?_, ?_, ?_⟩
    · have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      rw [this]
      omega
    · exact sq_le hm
    · exact sq_le ((Nat.pow_le_pow_left hk 2).trans hm)
    · exact sq_le ((Nat.pow_le_pow_left (by omega) 2).trans hm)
  · have reven : r % 2 = 0 := by omega
    let q := r / 2
    let k := m - q
    have hrq : r = 2 * q := by dsimp [q]; omega
    have hqpos : 0 < q := by omega
    have hqle : q ≤ m := by omega
    have hk : k + 1 ≤ m := by dsimp [k]; omega
    have hxm : (m + 1) ^ 2 ≤ n + 2 * m := by nlinarith
    refine ⟨m + 1, k, k + 1, ?_, ?_, ?_, ?_⟩
    · have hm_sq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have hk_sq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      rw [hm_sq, hk_sq]
      dsimp [k]
      omega
    · calc
        ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 * m : ℕ) : ℝ) := by exact_mod_cast hxm
        _ ≤ n + 2 * Real.sqrt n := by push_cast; nlinarith
    · exact sq_le ((Nat.pow_le_pow_left (by omega) 2).trans hm)
    · exact sq_le ((Nat.pow_le_pow_left hk 2).trans hm)
end Erdos1148
