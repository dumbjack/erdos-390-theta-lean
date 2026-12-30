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
module

public import Mathlib

/-!
# Erdős Problem 390 — Formal Proof

Upstream: https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/390.lean

Formal proof of the Erdős–Guy–Selfridge (1982) theorem:
`f n - 2 * n = Θ(n / log n)`, where `f n` is the smallest `m` such that `n!` is a product of
distinct integers greater than `n` with largest factor `m`.

*References:*
 - [erdosproblems.com/390](https://www.erdosproblems.com/390)
 - [EGS82] Erdős, P., R. K. Guy, and J. L. Selfridge. "Another Property of 239 and some related
    questions." Congr. Numer. 34 (1982): 243-257.
-/

@[expose] public section

open scoped Nat
open Filter Asymptotics Real

namespace Erdos390

/-- Let `f n` be the smallest integer for which `n!` can be represented as the product of distinct
integers greater than n, the largest of which is `f n`. -/
noncomputable def f (n : ℕ) : ℕ := sInf {m : ℕ | ∃ k, ∃ f : ℕ → ℕ, StrictMono f ∧
  n < f 0 ∧ f (k - 1) = m ∧ ∏ i < k, f i = n !}

/-! ### Helper lemmas: representing `n!` via a `Finset ℕ` -/

private lemma mem_repr_set_of_finset {n m : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Ioc n m) (hA_prod : ∏ a ∈ A, a = n !)
    (hm_mem : m ∈ A) :
    m ∈ {m' : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m' ∧ ∏ i < k, g i = n !} := by
  have hne : A.Nonempty := ⟨m, hm_mem⟩
  let k := A.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hne
  let e := A.orderEmbOfFin rfl
  let g : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else m + 1 + (i - k)
  refine ⟨k, g, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [g]
    split_ifs with hi hj hj
    · exact e.strictMono hij
    · have hle : e ⟨i, hi⟩ ≤ m := (Finset.mem_Ioc.mp (hA_sub (A.orderEmbOfFin_mem rfl _))).2
      omega
    · omega
    · omega
  · dsimp [g]
    rw [dite_eq_left hk_pos]
    exact (Finset.mem_Ioc.mp (hA_sub (A.orderEmbOfFin_mem rfl ⟨0, hk_pos⟩))).1
  · dsimp [g]
    have hlt : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
    rw [dite_eq_left hlt]
    have hlast : A.max' hne = m :=
      le_antisymm (Finset.mem_Ioc.mp (hA_sub (Finset.max'_mem A hne))).2
        (Finset.le_max' A m hm_mem)
    rw [← hlast]
    exact le_antisymm (Finset.le_max' A _ (A.orderEmbOfFin_mem rfl _)) (by
      have hmem : A.max' hne ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.max'_mem A hne
      rcases hmem with ⟨j, hj⟩
      rw [← hj]
      exact e.monotone (by exact Fin.mk_le_mk.mpr (by omega)))
  · rw [← hA_prod]
    calc ∏ i < k, g i
        = ∏ i ∈ Finset.range k, g i := Finset.prod_congr (by ext i; simp) (fun _ _ => rfl)
      _ = ∏ i : Fin k, g i.val := by rw [Fin.prod_univ_eq_prod_range]
      _ = ∏ i : Fin k, e i := Finset.prod_congr rfl fun i _ => by simp [g, i.isLt]
      _ = ∏ a ∈ A, a :=
            Finset.prod_bij (fun (i : Fin k) _ => e i)
              (fun i _ => A.orderEmbOfFin_mem rfl i)
              (fun _ _ _ _ h => e.injective h)
              (fun a ha => by
                have hmem : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
                rcases hmem with ⟨i, hi⟩
                exact ⟨i, Finset.mem_univ _, hi⟩)
              (fun _ _ => rfl)

private lemma f_le_of_finset {n M : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Ioc n M) (hA_prod : ∏ a ∈ A, a = n !) (hA_ne : A.Nonempty) :
    f n ≤ M := by
  let m := A.max' hA_ne
  have hm_mem : m ∈ A := Finset.max'_mem A hA_ne
  have hm_le : m ≤ M := (Finset.mem_Ioc.mp (hA_sub hm_mem)).2
  have hA_sub' : A ⊆ Finset.Ioc n m := fun x hx =>
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (hA_sub hx)).1, Finset.le_max' A x hx⟩
  exact le_trans (Nat.sInf_le (mem_repr_set_of_finset hA_sub' hA_prod hm_mem)) hm_le

private lemma exists_finset_of_mem_repr {n m : ℕ}
    (hm : m ∈ {m' : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m' ∧ ∏ i < k, g i = n !}) :
    ∃ A : Finset ℕ, A ⊆ Finset.Ioc n m ∧ ∏ a ∈ A, a = n ! := by
  rcases hm with ⟨k, g, hmono, hg0, hgm, hprod⟩
  let A := (Finset.range k).image g
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < k := Finset.mem_range.mp hi
    exact Finset.mem_Ioc.mpr
      ⟨lt_of_lt_of_le hg0 (hmono.monotone (Nat.zero_le i)),
       hgm ▸ hmono.monotone (by omega)⟩
  · rw [Finset.prod_image (fun _ _ _ _ h => hmono.injective h)]
    convert hprod using 1
    exact Finset.prod_congr (by ext i; simp) (fun _ _ => rfl)

/-! ### Prime number theorem bounds via `Nat.isEquivalent_primeCounting` -/

private lemma primeCounting_asymptotic_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (1 - ε) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1 + ε) * (x / Real.log x) := by
  have hlim : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (nhds 1) := by
    have h0 := Nat.isEquivalent_primeCounting.isLittleO
    have hev : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact ne_of_gt (div_pos (by linarith) (Real.log_pos hx))
    have ht : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x) / (x / Real.log x))
        atTop (nhds 0) :=
      (Asymptotics.isLittleO_iff_tendsto' (hev.mono fun x hx h => absurd h hx)).mp h0
    have h1 := ht.add_const (1 : ℝ)
    simp only [zero_add] at h1
    refine h1.congr' (hev.mono fun x hx => ?_)
    rw [sub_div, div_self hx, sub_add_cancel]
  filter_upwards [hlim.eventually (Icc_mem_nhds (by linarith : 1 - ε < 1) (by linarith : 1 < 1 + ε)),
      eventually_gt_atTop (1 : ℝ)] with x ⟨hlo, hhi⟩ hx
  have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
  exact ⟨(le_div_iff₀ hpos).mp hlo, (div_le_iff₀ hpos).mp hhi⟩

private lemma primeCounting_nat_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (Nat.primeCounting n : ℝ) ∧
      (Nat.primeCounting n : ℝ) ≤ (1 + ε) * ((n : ℝ) / Real.log (n : ℝ)) := by
  have h := tendsto_natCast_atTop_atTop.eventually (primeCounting_asymptotic_bounds hε)
  filter_upwards [h] with n hn
  simpa using hn

private lemma card_primes_Ioc (a b : ℕ) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  by_cases hab : a ≤ b
  · have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆ (Finset.range (b + 1)).filter Nat.Prime := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    have hsdiff : (Finset.Ioc a b).filter Nat.Prime =
        (Finset.range (b + 1)).filter Nat.Prime \ (Finset.range (a + 1)).filter Nat.Prime := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
      constructor
      · intro ⟨⟨ha, hb⟩, hp⟩; exact ⟨⟨by omega, hp⟩, fun ⟨h, _⟩ => by omega⟩
      · intro ⟨⟨hb, hp⟩, hna⟩; exact ⟨⟨by by_contra h; exact hna ⟨by omega, hp⟩, by omega⟩, hp⟩
    rw [hsdiff, Finset.card_sdiff]
    have hcard_inter : ((Finset.range (b + 1)).filter Nat.Prime ∩ (Finset.range (a + 1)).filter Nat.Prime) =
        (Finset.range (a + 1)).filter Nat.Prime := Finset.inter_eq_right.mpr hsub
    have hsdiff_card : ((Finset.Ioc a b).filter Nat.Prime).card =
        ((Finset.range (b + 1)).filter Nat.Prime).card - ((Finset.range (a + 1)).filter Nat.Prime).card := by
      rw [hsdiff, Finset.card_sdiff_of_subset hsub]
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rw [Finset.inter_eq_left.mpr hsub]
  · rw [Finset.Ioc_eq_empty_of_le (by omega)]
    simp only [Finset.filter_empty, Finset.card_empty]
    have hle : Nat.primeCounting b ≤ Nat.primeCounting a := Nat.monotone_primeCounting (by omega)
    omega

private lemma floor_mul_div (a b : ℕ) (hb : 0 < b) :
    ⌊(a : ℝ) / (b : ℝ)⌋₊ = a / b := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
  · rw [le_div_iff₀ hbR]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hbR]
    have : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
    have : a < (a / b + 1) * b := by linarith
    exact_mod_cast this

/-! ### Valuation bounds for factorials and central binomial coefficients -/

private lemma factorization_factorial_sub_le {p a d : ℕ} (hp : p.Prime) :
    ((a + d)!).factorization p - (a !).factorization p ≤
      d / (p - 1) + Nat.log p (a + d) := by
  set b := Nat.log p (a + d) + 1
  have h1 : ((a + d)!).factorization p = ∑ i ∈ Finset.Ico 1 b, (a + d) / p ^ i :=
    Nat.factorization_factorial hp (Nat.lt_succ_self _)
  have h2 : (a !).factorization p = ∑ i ∈ Finset.Ico 1 b, a / p ^ i :=
    Nat.factorization_factorial hp (lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_right a d))
      (Nat.lt_succ_self _))
  rw [h1, h2]
  have hsub : ∑ i ∈ Finset.Ico 1 b, (a + d) / p ^ i - ∑ i ∈ Finset.Ico 1 b, a / p ^ i =
      ∑ i ∈ Finset.Ico 1 b, ((a + d) / p ^ i - a / p ^ i) := by
    have hle : ∀ i ∈ Finset.Ico 1 b, a / p ^ i ≤ (a + d) / p ^ i := fun i _ =>
      Nat.div_le_div_right (Nat.le_add_right a d)
    have hadd : (∑ i ∈ Finset.Ico 1 b, ((a + d) / p ^ i - a / p ^ i)) +
        ∑ i ∈ Finset.Ico 1 b, a / p ^ i = ∑ i ∈ Finset.Ico 1 b, (a + d) / p ^ i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hle i hi)
    omega
  rw [hsub]
  have hstep : ∀ i ∈ Finset.Ico 1 b, (a + d) / p ^ i - a / p ^ i ≤ d / p ^ i + 1 := by
    intro i _
    have hp_pos : 0 < p ^ i := pow_pos hp.pos i
    have hdiv := Nat.div_add_mod a (p ^ i)
    have hdivd := Nat.div_add_mod d (p ^ i)
    have hmod_a : a % p ^ i < p ^ i := Nat.mod_lt a hp_pos
    have hmod_d : d % p ^ i < p ^ i := Nat.mod_lt d hp_pos
    have hlt : a + d < p ^ i * (a / p ^ i + d / p ^ i + 2) := by nlinarith
    have hle : (a + d) / p ^ i < a / p ^ i + d / p ^ i + 2 :=
      (Nat.div_lt_iff_lt_mul hp_pos).mpr (by linarith)
    exact Nat.sub_le_iff_le_add'.mpr (by omega)
  calc ∑ i ∈ Finset.Ico 1 b, ((a + d) / p ^ i - a / p ^ i)
      ≤ ∑ i ∈ Finset.Ico 1 b, (d / p ^ i + 1) := Finset.sum_le_sum hstep
    _ = (∑ i ∈ Finset.Ico 1 b, d / p ^ i) + (Finset.Ico 1 b).card := by
          rw [Finset.sum_add_distrib]; simp
    _ ≤ d / (p - 1) + Nat.log p (a + d) := by
          have hcard : (Finset.Ico 1 b).card = Nat.log p (a + d) := by simp [b]
          rw [hcard]
          gcongr
          have hfac : ∑ i ∈ Finset.Ico 1 b, d / p ^ i ≤ (d !).factorization p := by
            by_cases hd : d = 0
            · subst hd; simp
            · rw [Nat.factorization_factorial hp (Nat.lt_of_le_of_lt
                (Nat.log_mono_right (Nat.le_add_left d a)) (Nat.lt_succ_self _))]
          exact hfac.trans (Nat.factorization_factorial_le_div_pred hp d)

private lemma factorization_factorial_mono {a b : ℕ} (hab : a ≤ b) (q : ℕ) :
    (a !).factorization q ≤ (b !).factorization q :=
  Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b) |>.mpr
    (Nat.factorial_dvd_factorial hab) q

private lemma prod_Ioc_eq_div_factorial {n m : ℕ} (hnm : n ≤ m) :
    (∏ x ∈ Finset.Ioc n m, x) * n ! = m ! := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ioc_succ_top hk, mul_right_comm, ih, Nat.factorial_succ, mul_comm]

/-! ### Sum of `(j + 1) / 2 ^ j` bounded by `4` -/

private lemma sum_succ_div_two_pow_le_four (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j ≤ 4 := by
  have hclosed : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j =
        4 - (2 * (k : ℝ) + 4) / (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      rw [hpow]
      push_cast
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne]
      ring
  rw [hclosed N]
  have hnn : 0 ≤ (2 * (N : ℝ) + 4) / (2 : ℝ) ^ N := by positivity
  linarith

/-! ### Upper bound: `f n ≤ 2 * n + C * (n / log n)` (Erdős–Guy–Selfridge 1982) -/

/-- For every `x ≥ 1` and `n ≥ 1` with `x ≤ n`, there exists `u : ℕ` such that
`n < 2 ^ u * x ≤ 2 * n`. -/
private lemma exists_two_pow_mul_mem_Ioc {n x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ n) :
    ∃ u : ℕ, n < 2 ^ u * x ∧ 2 ^ u * x ≤ 2 * n := by
  induction h : n / x using Nat.strong_induction_on generalizing x with
  | _ q ih =>
    by_cases hgt : n < 2 * x
    · exact ⟨1, by simpa using hgt, by omega⟩
    · have h2x_le : 2 * x ≤ n := by omega
      have hdiv_lt : n / (2 * x) < n / x := by
        have h1 : 1 ≤ n / (2 * x) := Nat.div_pos h2x_le (by omega)
        have h2 : 2 * (n / (2 * x)) ≤ n / x := by
          rw [Nat.le_div_iff_mul_le hx_pos]
          have := Nat.div_mul_le_self n (2 * x)
          linarith
        omega
      obtain ⟨u, hu1, hu2⟩ := ih (n / (2 * x)) (by rw [← h]; exact hdiv_lt)
        (by omega) h2x_le rfl
      refine ⟨u + 1, ?_, ?_⟩
      · simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hu1
      · simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hu2

private noncomputable def shiftPow (n x : ℕ) : ℕ :=
  if h : 0 < x ∧ x ≤ n then (exists_two_pow_mul_mem_Ioc h.1 h.2).choose else 0

private lemma shiftPow_spec {n x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ n) :
    n < 2 ^ shiftPow n x * x ∧ 2 ^ shiftPow n x * x ≤ 2 * n := by
  unfold shiftPow
  rw [dite_eq_left (⟨hx_pos, hx_le⟩ : 0 < x ∧ x ≤ n)]
  exact (exists_two_pow_mul_mem_Ioc hx_pos hx_le).choose_spec

private lemma shiftPow_pos {n x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ n) :
    1 ≤ shiftPow n x := by
  have ⟨h1, _⟩ := shiftPow_spec hx_pos hx_le
  by_contra h0
  push Not at h0
  have : shiftPow n x = 0 := by omega
  rw [this, pow_zero, one_mul] at h1
  omega

private lemma shiftPow_le_of_lt {n x k : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ n)
    (h : n < 2 ^ k * x) : shiftPow n x ≤ k := by
  have ⟨_, h2⟩ := shiftPow_spec hx_pos hx_le
  by_contra hlt
  push Not at hlt
  have hge : 2 ^ (k + 1) ≤ 2 ^ shiftPow n x := Nat.pow_le_pow_right (by omega) hlt
  have : 2 * (2 ^ k * x) ≤ 2 ^ shiftPow n x * x := by
    calc 2 * (2 ^ k * x) = 2 ^ (k + 1) * x := by ring
      _ ≤ 2 ^ shiftPow n x * x := Nat.mul_le_mul_right x hge
  omega

private lemma upper_bound_explicit' {n : ℕ} (hn : 4 ≤ n) :
    let c := (2 * n).choose n
    let P_hi := c.primeFactors.filter (fun p => p ≠ 2 ∧ n < p ^ c.factorization p)
    let P_lo := c.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ c.factorization p ≤ n)
    let m := ∑ p ∈ P_lo, shiftPow n (p ^ c.factorization p)
    let D := P_hi.image (fun p => p ^ c.factorization p) ∪
             P_lo.image (fun p => 2 ^ shiftPow n (p ^ c.factorization p) * p ^ c.factorization p)
    c.factorization 2 ≤ m → m + D.card ≤ n →
    f n ≤ 2 * n + 2 * (m + D.card) := by
  intro c P_hi P_lo m D h2_le hmD_le
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have h2n_pos : 0 < 2 * n := by omega
  have hD_sub : D ⊆ Finset.Ioc n (2 * n) := by
    intro y hy
    rcases Finset.mem_union.mp hy with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
      exact Finset.mem_Ioc.mpr
        ⟨(Finset.mem_filter.mp hp).2.2,
         Nat.pow_factorization_choose_le (n := 2 * n) (k := n) h2n_pos⟩
    · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
      have ⟨hp_mem, _, hle⟩ := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have ⟨hs1, hs2⟩ := shiftPow_spec (pow_pos hp_prime.pos _) hle
      exact Finset.mem_Ioc.mpr ⟨hs1, hs2⟩
  have hdisj : Disjoint
      (P_hi.image (fun p => p ^ c.factorization p))
      (P_lo.image (fun p => 2 ^ shiftPow n (p ^ c.factorization p) * p ^ c.factorization p)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨q, hq, heq⟩
    have hq_mem : q ∈ c.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_pos : 0 < c.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization c ▸ hq_mem))
    have hq_dvd_y : q ∣ p ^ c.factorization p := by
      rw [← heq]; exact dvd_mul_of_dvd_right (dvd_pow_self q hq_pos.ne') _
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hq_dvd_y)
    subst hqp
    exact absurd (Finset.mem_filter.mp hp).2.2 (not_lt.mpr (Finset.mem_filter.mp hq).2.2)
  have hinj_hi : Set.InjOn (fun p => p ^ c.factorization p) P_hi := by
    intro p1 hp1 p2 hp2 heq
    have hp1_mem : p1 ∈ c.primeFactors := (Finset.mem_filter.mp hp1).1
    have hp2_mem : p2 ∈ c.primeFactors := (Finset.mem_filter.mp hp2).1
    have h1_prime : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
    have h2_prime : p2.Prime := Nat.prime_of_mem_primeFactors hp2_mem
    have h1_pos : 0 < c.factorization p1 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization c ▸ hp1_mem))
    have hdvd : p1 ∣ p2 ^ c.factorization p2 := by
      have h1 : p1 ∣ p1 ^ c.factorization p1 := dvd_pow_self p1 h1_pos.ne'
      change p1 ^ c.factorization p1 = p2 ^ c.factorization p2 at heq
      exact heq ▸ h1
    exact (Nat.prime_dvd_prime_iff_eq h1_prime h2_prime).mp (h1_prime.dvd_of_dvd_pow hdvd)
  have hinj_lo : Set.InjOn
      (fun p => 2 ^ shiftPow n (p ^ c.factorization p) * p ^ c.factorization p) P_lo := by
    intro p1 hp1 p2 hp2 heq
    have hp1_mem : p1 ∈ c.primeFactors := (Finset.mem_filter.mp hp1).1
    have hp2_mem : p2 ∈ c.primeFactors := (Finset.mem_filter.mp hp2).1
    have hp1_ne2 : p1 ≠ 2 := (Finset.mem_filter.mp hp1).2.1
    have h1_prime : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
    have h2_prime : p2.Prime := Nat.prime_of_mem_primeFactors hp2_mem
    have h1_pos : 0 < c.factorization p1 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization c ▸ hp1_mem))
    have hdvd : p1 ∣ 2 ^ shiftPow n (p2 ^ c.factorization p2) * p2 ^ c.factorization p2 := by
      have h1 : p1 ∣ 2 ^ shiftPow n (p1 ^ c.factorization p1) * p1 ^ c.factorization p1 :=
        dvd_mul_of_dvd_right (dvd_pow_self p1 h1_pos.ne') _
      change 2 ^ shiftPow n (p1 ^ c.factorization p1) * p1 ^ c.factorization p1 =
        2 ^ shiftPow n (p2 ^ c.factorization p2) * p2 ^ c.factorization p2 at heq
      exact heq ▸ h1
    rcases h1_prime.dvd_mul.mp hdvd with h2 | hp2d
    · exact absurd ((Nat.prime_dvd_prime_iff_eq h1_prime Nat.prime_two).mp
        (h1_prime.dvd_of_dvd_pow h2)) hp1_ne2
    · exact (Nat.prime_dvd_prime_iff_eq h1_prime h2_prime).mp (h1_prime.dvd_of_dvd_pow hp2d)
  have hprod_D : ∏ y ∈ D, y = 2 ^ (m - c.factorization 2) * c := by
    rw [Finset.prod_union hdisj, Finset.prod_image hinj_hi, Finset.prod_image hinj_lo]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hc_prod : c = ∏ p ∈ c.primeFactors, p ^ c.factorization p := by
      have h := Nat.prod_factorization_pow_eq_self hc_pos.ne'
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    have hdisj_p : Disjoint P_hi P_lo := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact absurd (Finset.mem_filter.mp h1).2.2 (not_lt.mpr (Finset.mem_filter.mp h2).2.2)
    have h2_not : 2 ∉ P_hi ∪ P_lo := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1 rfl
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have hprod_rest : (∏ p ∈ P_hi, p ^ c.factorization p) *
        (∏ p ∈ P_lo, p ^ c.factorization p) * 2 ^ c.factorization 2 = c := by
      rw [← Finset.prod_union hdisj_p]
      by_cases h2in : 2 ∈ c.primeFactors
      · have hsplit : c.primeFactors = insert 2 (P_hi ∪ P_lo) := by
          ext p
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, P_hi, P_lo]
          constructor
          · intro hp
            by_cases hp2 : p = 2
            · exact Or.inl hp2
            · by_cases hgt : n < p ^ c.factorization p
              · exact Or.inr (Or.inl ⟨hp, hp2, hgt⟩)
              · exact Or.inr (Or.inr ⟨hp, hp2, by omega⟩)
          · rintro (rfl | ⟨hp, _, _⟩ | ⟨hp, _, _⟩)
            · exact h2in
            · exact hp
            · exact hp
        rw [mul_comm, ← Finset.prod_insert (f := fun p => p ^ c.factorization p) h2_not,
            ← hsplit, ← hc_prod]
      · have hsplit : c.primeFactors = P_hi ∪ P_lo := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, P_hi, P_lo]
          constructor
          · intro hp
            have hp2 : p ≠ 2 := fun h => h2in (h ▸ hp)
            by_cases hgt : n < p ^ c.factorization p
            · exact Or.inl ⟨hp, hp2, hgt⟩
            · exact Or.inr ⟨hp, hp2, by omega⟩
          · rintro (⟨hp, _, _⟩ | ⟨hp, _, _⟩) <;> exact hp
        have h0 : c.factorization 2 = 0 := by
          by_contra hne
          exact h2in (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
            (Nat.prime_two.dvd_iff_one_le_factorization hc_pos.ne').mpr (by omega), hc_pos.ne'⟩)
        rw [h0, pow_zero, mul_one, ← hsplit, ← hc_prod]
    calc (∏ p ∈ P_hi, p ^ c.factorization p) * (2 ^ m * ∏ p ∈ P_lo, p ^ c.factorization p)
        = 2 ^ (m - c.factorization 2) *
          ((∏ p ∈ P_hi, p ^ c.factorization p) * (∏ p ∈ P_lo, p ^ c.factorization p) *
            2 ^ c.factorization 2) := by
          rw [show 2 ^ m = 2 ^ (m - c.factorization 2) * 2 ^ c.factorization 2 by
            rw [← pow_add, Nat.sub_add_cancel h2_le]]
          ring
      _ = 2 ^ (m - c.factorization 2) * c := by rw [hprod_rest]
  let m' := m - c.factorization 2
  let A₀ := Finset.Ioc n (2 * n) \ D
  have hA₀_prod : 2 ^ m' * ∏ a ∈ A₀, a = n ! := by
    have hmul : (∏ a ∈ A₀, a) * (∏ y ∈ D, y) = ∏ x ∈ Finset.Ioc n (2 * n), x :=
      Finset.prod_sdiff hD_sub
    have hfact : (∏ x ∈ Finset.Ioc n (2 * n), x) * n ! = (2 * n)! :=
      prod_Ioc_eq_div_factorial (by omega)
    have hchoose : c * n ! * n ! = (2 * n)! := by
      have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
      simpa [c, show 2 * n - n = n by omega] using this
    have hkey : (2 ^ m' * ∏ a ∈ A₀, a) * (c * n !) = n ! * (c * n !) := by
      calc (2 ^ m' * ∏ a ∈ A₀, a) * (c * n !)
          = (∏ a ∈ A₀, a) * (2 ^ m' * c) * n ! := by ring
        _ = (∏ a ∈ A₀, a) * (∏ y ∈ D, y) * n ! := by rw [hprod_D]
        _ = (∏ x ∈ Finset.Ioc n (2 * n), x) * n ! := by rw [hmul]
        _ = (2 * n)! := hfact
        _ = c * n ! * n ! := hchoose.symm
        _ = n ! * (c * n !) := by ring
    exact Nat.eq_of_mul_eq_mul_right (mul_pos hc_pos (Nat.factorial_pos n)) hkey
  have hm'_le : m' ≤ m := Nat.sub_le _ _
  have hbound : n + m' + D.card ≤ 2 * n := by omega
  let W := A₀ ∩ Finset.Ioc n (n + m' + D.card)
  have hW_card : m' ≤ W.card := by
    have hW_eq : W = Finset.Ioc n (n + m' + D.card) \ D := by
      ext x
      simp only [W, A₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hxD⟩, hlo, hhi⟩; exact ⟨⟨hlo, hhi⟩, hxD⟩
      · rintro ⟨⟨hlo, hhi⟩, hxD⟩; exact ⟨⟨⟨hlo, by omega⟩, hxD⟩, hlo, hhi⟩
    rw [hW_eq]
    have h1 : (Finset.Ioc n (n + m' + D.card)).card - D.card ≤
        (Finset.Ioc n (n + m' + D.card) \ D).card := Finset.le_card_sdiff D _
    have h2 : (Finset.Ioc n (n + m' + D.card)).card = m' + D.card := by
      rw [Nat.card_Ioc]; omega
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hW_card
  let A := (A₀ \ S) ∪ S.image (2 * ·)
  have hS_A₀ : S ⊆ A₀ := fun x hx => (Finset.mem_inter.mp (hS_sub hx)).1
  have hA_disj : Disjoint (A₀ \ S) (S.image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hy_le : y ≤ 2 * n :=
      (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy1).1).1).2
    rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
    have hx_gt : n < x := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS_sub hx)).2).1
    omega
  have hA_sub : A ⊆ Finset.Ioc n (2 * n + 2 * (m + D.card)) := by
    intro y hy
    rcases Finset.mem_union.mp hy with h1 | h2
    · have := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
      exact Finset.mem_Ioc.mpr ⟨this.1, by omega⟩
    · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
      have := Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS_sub hx)).2
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hA_prod : ∏ a ∈ A, a = n ! := by
    rw [Finset.prod_union hA_disj, Finset.prod_image (fun _ _ _ _ h => by omega)]
    calc (∏ a ∈ A₀ \ S, a) * (∏ x ∈ S, 2 * x)
        = (∏ a ∈ A₀ \ S, a) * (2 ^ S.card * ∏ x ∈ S, x) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = 2 ^ m' * ((∏ a ∈ A₀ \ S, a) * ∏ x ∈ S, x) := by rw [hS_card]; ring
      _ = 2 ^ m' * ∏ a ∈ A₀, a := by rw [Finset.prod_sdiff hS_A₀]
      _ = n ! := hA₀_prod
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.prod_empty] at hA_prod
    have : 2 ≤ n ! := le_trans (by decide : 2 ≤ 2 !) (Nat.factorial_le (by omega))
    omega
  exact f_le_of_finset hA_sub hA_prod hA_ne

/-! ### Asymptotic Upper & Lower Bounds -/

private lemma eventually_log_sq_div_sqrt :
    ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (2 * n : ℝ) + 1) * (Real.log (2 * n : ℝ) / Real.log 2 + 1) ≤
      (n : ℝ) / Real.log (n : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / Real.sqrt x) atTop (nhds 0) := by
    have hsq := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero.pow 2
    rw [zero_pow (by norm_num)] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]
    norm_num
  have h3 : Tendsto (fun n : ℕ =>
      8 * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ))) atTop (nhds 0) := by
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul 8
  have hbig : Tendsto (fun n : ℕ =>
      ((Real.sqrt (2 * n : ℝ) + 1) * (Real.log (2 * n : ℝ) / Real.log 2 + 1)) /
      ((n : ℝ) / Real.log (n : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h1_nn : 0 ≤ Real.log (2 * n : ℝ) / Real.log 2 + 1 :=
        add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
          zero_le_one
      exact div_nonneg (mul_nonneg (by positivity) h1_nn)
        (div_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    · filter_upwards [eventually_ge_atTop 16] with n hn
      have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
      have hlogn_ge : 2 ≤ Real.log (n : ℝ) := by
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 2) (by
              have he := Real.exp_one_lt_d9
              have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
              nlinarith)
      have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2n_le : Real.log (2 * n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ n)]
      have hsqrt_le : Real.sqrt (2 * n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h1 : Real.sqrt (2 * n : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num)]
          exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
        have hsqn : 2 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith
      have hfac_le : Real.log (2 * n : ℝ) / Real.log 2 + 1 ≤ 4 * Real.log (n : ℝ) := by
        have hdiv : Real.log (2 * n : ℝ) / Real.log 2 ≤ 3 * Real.log (n : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        linarith
      have hfac_nn : 0 ≤ Real.log (2 * n : ℝ) / Real.log 2 + 1 :=
        add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
          zero_le_one
      rw [div_div_eq_mul_div]
      calc (Real.sqrt (2 * n : ℝ) + 1) * (Real.log (2 * n : ℝ) / Real.log 2 + 1) *
            Real.log (n : ℝ) / (n : ℝ)
          ≤ (2 * Real.sqrt (n : ℝ)) * (4 * Real.log (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ) := by
            gcongr
        _ = 8 * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := by
            have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            have hnsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              (Real.mul_self_sqrt (by linarith)).symm
            have hgoal : (2 * Real.sqrt (n : ℝ)) * (4 * Real.log (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) =
                8 * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := by
              rw [hnsq]
              set s := Real.sqrt (n : ℝ)
              field_simp [hs_ne]
              rw [Real.sq_sqrt (by positivity)]
              ring
            calc (2 * Real.sqrt (n : ℝ)) * (4 * Real.log (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ)
                = (2 * Real.sqrt (n : ℝ)) * (4 * Real.log (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) := by ring
              _ = 8 * ((Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) := hgoal
  filter_upwards [hbig.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 3] with n hn hge
  have hpos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < n)) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  exact ((div_lt_one hpos).mp hn).le

private lemma eventually_log_le_div {K c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      K * (Real.log (3 * n : ℝ) / Real.log 2) ≤ c * ((n : ℝ) / Real.log (n : ℝ)) := by
  by_cases hK : K ≤ 0
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : K * (Real.log (3 * n : ℝ) / Real.log 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK
        (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
    have h2 : 0 ≤ c * ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_nonneg hc.le (div_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    linarith
  push Not at hK
  have hsq := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).pow 2
  rw [zero_pow (by norm_num)] at hsq
  have hdom : Tendsto (fun n : ℕ =>
      (4 * K) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) atTop (nhds 0) := by
    have h4 := hsq.const_mul (4 * K)
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hnR.le]
    norm_num
  have hlim : Tendsto (fun n : ℕ =>
      (K * (Real.log (3 * n : ℝ) / Real.log 2)) / ((n : ℝ) / Real.log (n : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (mul_nonneg hK.le (div_nonneg (Real.log_nonneg (by linarith))
        (Real.log_nonneg (by norm_num))))
        (div_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    · filter_upwards [eventually_ge_atTop 16] with n hn
      have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog3n : Real.log (3 * n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have h3n : (3 * n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc Real.log (3 * n : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) h3n
          _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log (3 * n : ℝ) / Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)]
      rw [div_div_eq_mul_div]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      calc K * (Real.log (3 * n : ℝ) / Real.log 2) * Real.log (n : ℝ) / (n : ℝ)
          ≤ K * (4 * Real.log (n : ℝ)) * Real.log (n : ℝ) / (n : ℝ) := by gcongr
        _ = (4 * K) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by ring
  filter_upwards [hlim.eventually (Iio_mem_nhds hc), eventually_ge_atTop 3] with n hn hge
  have hpos : 0 < (n : ℝ) / Real.log (n : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < n)) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  exact ((div_lt_iff₀ hpos).mp hn).le

private lemma eventually_upper_bound :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (f n : ℝ) - 2 * n ≤ C * ((n : ℝ) / Real.log (n : ℝ)) := by
  refine ⟨40, by norm_num, ?_⟩
  have hpc_big : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, Real.sqrt (2 * n : ℝ) ≤ (m : ℝ) → m ≤ 2 * n →
      (Nat.primeCounting m : ℝ) ≤ 3 * ((m : ℝ) / Real.log (n : ℝ)) := by
    have hpc := primeCounting_asymptotic_bounds (ε := 1 / 2) (by norm_num)
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hpc
    have hsqrt_ge : ∀ᶠ n : ℕ in atTop, max X 2 ≤ Real.sqrt (2 * n : ℝ) := by
      have ht : Tendsto (fun n : ℕ => Real.sqrt (2 * n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      exact ht.eventually (eventually_ge_atTop (max X 2))
    filter_upwards [hsqrt_ge, eventually_ge_atTop 4] with n hsn hn m hm_lo hm_hi
    have hmX : X ≤ (m : ℝ) := le_trans (le_max_left _ _) (le_trans hsn hm_lo)
    have hbound := (hX (m : ℝ) hmX).2
    have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
    rw [hfl] at hbound
    have hlog_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ≤ (m : ℝ) := by
        refine le_trans ?_ hm_lo
        exact Real.sqrt_le_sqrt (by linarith)
      calc (1 / 2 : ℝ) * Real.log (n : ℝ)
          = Real.log (Real.sqrt (n : ℝ)) := by
              rw [Real.log_sqrt (by positivity)]; ring
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))) hsq
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hm_nn : (0 : ℝ) ≤ m := by positivity
    calc (Nat.primeCounting m : ℝ)
        ≤ (3 / 2 : ℝ) * ((m : ℝ) / Real.log (m : ℝ)) := by linarith
      _ ≤ (3 / 2 : ℝ) * ((m : ℝ) / ((1 / 2 : ℝ) * Real.log (n : ℝ))) := by gcongr
      _ = 3 * ((m : ℝ) / Real.log (n : ℝ)) := by ring
  have hpc_23 := (show Tendsto (fun n : ℕ => (2 * n : ℝ) / 3) atTop atTop from
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_div_const (by norm_num)).eventually
    (primeCounting_asymptotic_bounds (ε := 1 / 100) (by norm_num))
  have hpc_12 := (show Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop from
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)).eventually
    (primeCounting_asymptotic_bounds (ε := 1 / 100) (by norm_num))
  have hsmall_n : ∀ᶠ n : ℕ in atTop, 20 * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n : ℝ) := by
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (20 : ℝ))
    filter_upwards [hlog, eventually_ge_atTop 1] with n hln hn
    have hpos : (0 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hln
    have hn_nn : (0 : ℝ) ≤ n := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_right hln hn_nn
  have hlog_ge20 : ∀ᶠ n : ℕ in atTop, 20 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 20)
  filter_upwards [eventually_ge_atTop 100, hpc_big, eventually_log_sq_div_sqrt,
      eventually_log_le_div (K := 1) (c := 1 / 10) (by norm_num),
      hpc_23, hpc_12, hsmall_n, hlog_ge20]
    with n hn hpc_b hsqrt_o hlog2_le h23 h12 hsn hlg
  let c := (2 * n).choose n
  let P_hi := c.primeFactors.filter (fun p => p ≠ 2 ∧ n < p ^ c.factorization p)
  let P_lo := c.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ c.factorization p ≤ n)
  let m := ∑ p ∈ P_lo, shiftPow n (p ^ c.factorization p)
  let D := P_hi.image (fun p => p ^ c.factorization p) ∪
           P_lo.image (fun p => 2 ^ shiftPow n (p ^ c.factorization p) * p ^ c.factorization p)
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hnr_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (by positivity) hlog_pos
  -- Bound D.card ≤ 3 * (n / log n)? Wait: D.card ≤ π(2n) ≤ 6 * (n / log n)
  have hD_card_le : (D.card : ℝ) ≤ 6 * ((n : ℝ) / Real.log (n : ℝ)) := by
    have h1 : D.card ≤ P_hi.card + P_lo.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have h2 : P_hi.card + P_lo.card ≤ c.primeFactors.card := by
      have hdisj : Disjoint P_hi P_lo := by
        rw [Finset.disjoint_left]
        intro p ha hb
        exact absurd (Finset.mem_filter.mp ha).2.2 (not_lt.mpr (Finset.mem_filter.mp hb).2.2)
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_le_card fun p hp => ?_
      rcases Finset.mem_union.mp hp with ha | hb
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp hb).1
    have h3 : c.primeFactors.card ≤ Nat.primeCounting (2 * n) := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      refine Finset.card_le_card fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_range]
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hple : p ≤ 2 * n := by
        have hpos : 1 ≤ c.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization c ▸ hp))
        have hpow : p ^ c.factorization p ≤ 2 * n :=
          Nat.pow_factorization_choose_le (n := 2 * n) (k := n) (by omega)
        exact le_trans (by simpa using Nat.pow_le_pow_right hpp.pos hpos) hpow
      exact ⟨by omega, hpp⟩
    have h4 : (Nat.primeCounting (2 * n) : ℝ) ≤ 6 * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hsq : Real.sqrt (2 * n : ℝ) ≤ (2 * n : ℕ) := by
        rw [Real.sqrt_le_iff]
        have h2n : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith [show (100 : ℝ) ≤ n by exact_mod_cast hn]
        exact ⟨by positivity, by push_cast at h2n ⊢; nlinarith⟩
      have h := hpc_b (2 * n) hsq le_rfl
      have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
      rw [hcast] at h
      have hring : 3 * (2 * (n : ℝ) / Real.log (n : ℝ)) = 6 * ((n : ℝ) / Real.log (n : ℝ)) := by ring
      linarith
    exact le_trans (by exact_mod_cast (h1.trans (h2.trans h3))) h4
  -- Bound m ≤ 13 * (n / log n) by splitting P_lo at p^2 ≤ 2n
  have hm_le : (m : ℝ) ≤ 13 * ((n : ℝ) / Real.log (n : ℝ)) := by
    let P_sm := P_lo.filter (fun p => p ^ 2 ≤ 2 * n)
    let P_bg := P_lo.filter (fun p => 2 * n < p ^ 2)
    have hsplit : m = (∑ p ∈ P_sm, shiftPow n (p ^ c.factorization p)) +
        (∑ p ∈ P_bg, shiftPow n (p ^ c.factorization p)) := by
      have hU : P_lo = P_sm ∪ P_bg := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, P_sm, P_bg]
        constructor
        · intro hp; by_cases h : p ^ 2 ≤ 2 * n <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩]
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hD : Disjoint P_sm P_bg := by
        rw [Finset.disjoint_left]
        intro p ha hb
        exact absurd (Finset.mem_filter.mp ha).2 (not_le.mpr (Finset.mem_filter.mp hb).2)
      show ∑ p ∈ P_lo, shiftPow n (p ^ c.factorization p) = _
      rw [hU, Finset.sum_union hD]
    have hsm_le : ((∑ p ∈ P_sm, shiftPow n (p ^ c.factorization p) : ℕ) : ℝ) ≤
        (n : ℝ) / Real.log (n : ℝ) := by
      have hterm : ∀ p ∈ P_sm, shiftPow n (p ^ c.factorization p) ≤ Nat.log 2 n + 1 := by
        intro p hp
        have ⟨hp_mem, _, hle⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        have hpp := Nat.prime_of_mem_primeFactors hp_mem
        refine shiftPow_le_of_lt (pow_pos hpp.pos _) hle ?_
        calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
          _ ≤ 2 ^ (Nat.log 2 n + 1) * p ^ c.factorization p :=
              Nat.le_mul_of_pos_right _ (pow_pos hpp.pos _)
      have hcard_sm : P_sm.card ≤ ⌊Real.sqrt (2 * n : ℝ)⌋₊ + 1 := by
        have hsub : P_sm ⊆ Finset.range (⌊Real.sqrt (2 * n : ℝ)⌋₊ + 1) := by
          intro p hp
          rw [Finset.mem_range]
          have hp2 : p ^ 2 ≤ 2 * n := (Finset.mem_filter.mp hp).2
          have hp_le : (p : ℝ) ≤ Real.sqrt (2 * n : ℝ) := by
            rw [Real.le_sqrt (by positivity) (by positivity)]
            exact_mod_cast hp2
          have : p ≤ ⌊Real.sqrt (2 * n : ℝ)⌋₊ := Nat.le_floor hp_le
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hlog_bd : (Nat.log 2 n : ℝ) ≤ Real.log (2 * n : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
        have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (2 * n : ℝ) := by
          exact_mod_cast le_trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0)) (by omega : n ≤ 2 * n)
        exact Real.log_le_log (by positivity) hpow_le
      have hsum_nat : ∑ p ∈ P_sm, shiftPow n (p ^ c.factorization p) ≤
          P_sm.card * (Nat.log 2 n + 1) := by
        simpa using Finset.sum_le_sum hterm
      have hcard_le : (P_sm.card : ℝ) ≤ Real.sqrt (2 * n : ℝ) + 1 := by
        have hfl_le : (⌊Real.sqrt (2 * n : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (2 * n : ℝ) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        have h1 : (P_sm.card : ℝ) ≤ (⌊Real.sqrt (2 * n : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_sm
        linarith
      calc ((∑ p ∈ P_sm, shiftPow n (p ^ c.factorization p) : ℕ) : ℝ)
          ≤ (P_sm.card : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hsum_nat
        _ ≤ (Real.sqrt (2 * n : ℝ) + 1) * (Real.log (2 * n : ℝ) / Real.log 2 + 1) := by gcongr
        _ ≤ (n : ℝ) / Real.log (n : ℝ) := hsqrt_o
    have hbg_le : ((∑ p ∈ P_bg, shiftPow n (p ^ c.factorization p) : ℕ) : ℝ) ≤
        12 * ((n : ℝ) / Real.log (n : ℝ)) := by
      -- Every p ∈ P_bg has c.factorization p = 1 and √(2n) < p ≤ n
      let J := Nat.log 2 n + 1
      have hterm_eq : ∀ p ∈ P_bg, c.factorization p = 1 := by
        intro p hp
        have hp_lo := (Finset.mem_filter.mp hp).1
        have hp_mem := (Finset.mem_filter.mp hp_lo).1
        have hp_gt : 2 * n < p ^ 2 := (Finset.mem_filter.mp hp).2
        have hle1 : c.factorization p ≤ 1 := Nat.factorization_choose_le_one hp_gt
        have hge1 : 1 ≤ c.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization c ▸ hp_mem))
        omega
      -- Group P_bg by j = shiftPow n p - 1 ∈ range J (so p ≤ n / 2^j and √(2n) < n / 2^j)
      let B_of : ℕ → Finset ℕ := fun j => P_bg.filter (fun p => shiftPow n p = j + 1)
      have hcov : P_bg ⊆ (Finset.range J).biUnion B_of := by
        intro p hp
        have ⟨hp_mem, _, hle⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        have hpp := Nat.prime_of_mem_primeFactors hp_mem
        rw [hterm_eq p hp, pow_one] at hle
        have hpos := shiftPow_pos hpp.pos hle
        have hub : shiftPow n p ≤ J := by
          refine shiftPow_le_of_lt hpp.pos hle ?_
          calc n < 2 ^ J := Nat.lt_pow_succ_log_self (by omega) n
            _ ≤ 2 ^ J * p := Nat.le_mul_of_pos_right _ hpp.pos
        rw [Finset.mem_biUnion]
        exact ⟨shiftPow n p - 1, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨hp, by omega⟩⟩
      have hsum_le : ∑ p ∈ P_bg, shiftPow n (p ^ c.factorization p) ≤
          ∑ j ∈ Finset.range J, (j + 1) * (B_of j).card := by
        calc ∑ p ∈ P_bg, shiftPow n (p ^ c.factorization p)
            = ∑ p ∈ P_bg, shiftPow n p := Finset.sum_congr rfl fun p hp => by rw [hterm_eq p hp, pow_one]
          _ ≤ ∑ p ∈ (Finset.range J).biUnion B_of, shiftPow n p :=
              Finset.sum_le_sum_of_subset hcov
          _ = ∑ j ∈ Finset.range J, ∑ p ∈ B_of j, shiftPow n p :=
              Finset.sum_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun p hpi hpj =>
                hij (by
                  have hi := (Finset.mem_filter.mp hpi).2
                  have hj := (Finset.mem_filter.mp hpj).2
                  omega))
          _ = ∑ j ∈ Finset.range J, (j + 1) * (B_of j).card := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have : ∀ p ∈ B_of j, shiftPow n p = j + 1 := fun p hp => (Finset.mem_filter.mp hp).2
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      have hB_card : ∀ j ∈ Finset.range J, ((B_of j).card : ℝ) ≤
          3 * ((n : ℝ) / Real.log (n : ℝ)) / (2 : ℝ) ^ j := by
        intro j _
        by_cases hemp : (B_of j).Nonempty
        · obtain ⟨p0, hp0⟩ := hemp
          have hp0_bg := (Finset.mem_filter.mp hp0).1
          have hp0_sh := (Finset.mem_filter.mp hp0).2
          have hp0_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp0_bg).1).1
          have hp0_le : p0 ≤ n := by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp0_bg).1).2.2
            rwa [hterm_eq p0 hp0_bg, pow_one] at this
          have hp0_gt : 2 * n < p0 ^ 2 := (Finset.mem_filter.mp hp0_bg).2
          have h2j_p0 : 2 ^ j * p0 ≤ n := by
            have ⟨_, h2⟩ := shiftPow_spec (Nat.prime_of_mem_primeFactors hp0_mem).pos hp0_le
            have h2k : 2 ^ j * p0 ≤ n := by
              rw [hp0_sh, pow_succ] at h2
              linarith
            exact h2k
          have hp0_le_div : p0 ≤ n / 2 ^ j := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
          have hdiv_ge_sqrt : Real.sqrt (2 * n : ℝ) ≤ ((n / 2 ^ j : ℕ) : ℝ) := by
            have : Real.sqrt (2 * n : ℝ) ≤ (p0 : ℝ) := by
              rw [Real.sqrt_le_left (by positivity)]; exact_mod_cast hp0_gt.le
            exact le_trans this (by exact_mod_cast hp0_le_div)
          have hcard_nat : (B_of j).card ≤ Nat.primeCounting (n / 2 ^ j) := by
            rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
            refine Finset.card_le_card fun p hp => ?_
            rw [Finset.mem_filter, Finset.mem_range]
            have hp_bg := (Finset.mem_filter.mp hp).1
            have hp_sh := (Finset.mem_filter.mp hp).2
            have hp_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_bg).1).1
            have hpp := Nat.prime_of_mem_primeFactors hp_mem
            have hp_le : p ≤ n := by
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_bg).1).2.2
              rwa [hterm_eq p hp_bg, pow_one] at this
            have ⟨_, h2⟩ := shiftPow_spec hpp.pos hp_le
            have h2k : 2 ^ j * p ≤ n := by
              rw [hp_sh, pow_succ] at h2
              linarith
            have hdiv : p ≤ n / 2 ^ j := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact h2k)
            exact ⟨by omega, hpp⟩
          have hpcj := hpc_b (n / 2 ^ j) hdiv_ge_sqrt (by
            have := Nat.div_le_self n (2 ^ j); omega)
          have hdiv_le : ((n / 2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ j := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self n (2 ^ j)
          calc ((B_of j).card : ℝ)
              ≤ (Nat.primeCounting (n / 2 ^ j) : ℝ) := by exact_mod_cast hcard_nat
            _ ≤ 3 * (((n / 2 ^ j : ℕ) : ℝ) / Real.log (n : ℝ)) := hpcj
            _ ≤ 3 * (((n : ℝ) / (2 : ℝ) ^ j) / Real.log (n : ℝ)) := by gcongr
            _ = 3 * ((n : ℝ) / Real.log (n : ℝ)) / (2 : ℝ) ^ j := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
          positivity
      calc ((∑ p ∈ P_bg, shiftPow n (p ^ c.factorization p) : ℕ) : ℝ)
          ≤ ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) * ((B_of j).card : ℝ) := by
              exact_mod_cast hsum_le
        _ ≤ ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) *
              (3 * ((n : ℝ) / Real.log (n : ℝ)) / (2 : ℝ) ^ j) := by
              refine Finset.sum_le_sum fun j hj => by gcongr; exact hB_card j hj
        _ = 3 * ((n : ℝ) / Real.log (n : ℝ)) *
              ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 3 * ((n : ℝ) / Real.log (n : ℝ)) * 4 := by
              gcongr; exact sum_succ_div_two_pow_le_four J
        _ = 12 * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have hsplitR : (m : ℝ) = ((∑ p ∈ P_sm, shiftPow n (p ^ c.factorization p) : ℕ) : ℝ) +
        ((∑ p ∈ P_bg, shiftPow n (p ^ c.factorization p) : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    linarith
  -- Show c.factorization 2 ≤ m using primes in (n/2, 2n/3]
  have h2_le_m : c.factorization 2 ≤ m := by
    let P_mid := (Finset.Ioc (n / 2) (2 * n / 3)).filter Nat.Prime
    have hsub : P_mid ⊆ P_lo := by
      intro p hp
      have ⟨hp_Ioc, hp_prime⟩ := Finset.mem_filter.mp hp
      have ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hp_Ioc
      have hp_ne2 : p ≠ 2 := by omega
      have hfac1 : 1 ≤ c.factorization p := by
        -- Prove p ∣ c directly from 3*p ≤ 2*n and 2*p > n
        have hm_fac : 3 ≤ ((2 * n)!).factorization p := by
          have h1 : 3 ≤ 2 * n / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by omega)
          have h2 : 2 * n / p ≤ ((2 * n)!).factorization p := by
            rw [Nat.factorization_factorial hp_prime (Nat.lt_succ_self (Nat.log p (2 * n)))]
            have hlog1 : 1 ≤ Nat.log p (2 * n) :=
              Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using (by omega : p ≤ 2 * n))
            simpa using Finset.single_le_sum (fun i _ => Nat.zero_le (2 * n / p ^ i))
              (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog1⟩)
          omega
        have hn_fac : (n !).factorization p ≤ 1 := by
          rw [Nat.factorization_factorial hp_prime (Nat.lt_succ_self (Nat.log p n))]
          have hlog : Nat.log p n < 2 :=
            (Nat.log_lt_iff_lt_pow hp_prime.one_lt (by omega)).mpr (by
              have h2 : n < 2 * p := by omega
              have h3 : 2 ≤ p := hp_prime.two_le
              have h4 : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p h3
              omega)
          by_cases h0 : Nat.log p n = 0
          · simp [h0]
          · have h1 : Nat.log p n = 1 := by omega
            simp [h1]
            have hdiv : n / p < 2 := Nat.div_lt_of_lt_mul (by omega)
            omega
        have hch : c * n ! * n ! = (2 * n)! := by
          have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
          simpa [c, show 2 * n - n = n by omega] using this
        have hfe := congrArg (fun x => x.factorization p) hch
        simp only [Nat.factorization_mul hc_pos.ne' (Nat.factorial_ne_zero n),
          Nat.factorization_mul (mul_ne_zero hc_pos.ne' (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
          Finsupp.add_apply] at hfe
        have h2n_ge3 : 3 ≤ ((2 * n)!).factorization p := hm_fac
        omega
      have hp_mem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp_prime, (hp_prime.dvd_iff_one_le_factorization hc_pos.ne').mpr hfac1, hc_pos.ne'⟩
      have hfac_eq1 : c.factorization p = 1 := by
        have hle1 : c.factorization p ≤ 1 := Nat.factorization_choose_le_one (by
          have h1 : n / 2 < p := hlo
          have h2 : 2 ≤ p := hp_prime.two_le
          have h3 : n < 2 * p := by omega
          have h4 : 2 * n < 4 * p := by omega
          have h5 : 4 ≤ p := by omega
          calc 2 * n < 4 * p := h4
            _ ≤ p * p := Nat.mul_le_mul_right p h5
            _ = p ^ 2 := by rw [sq])
        omega
      exact Finset.mem_filter.mpr ⟨hp_mem, hp_ne2, by rw [hfac_eq1, pow_one]; omega⟩
    have hcard_le_m : P_mid.card ≤ m := by
      calc P_mid.card = ∑ _p ∈ P_mid, 1 := by simp
        _ ≤ ∑ p ∈ P_mid, shiftPow n (p ^ c.factorization p) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have ⟨hp_mem, _, hle⟩ := Finset.mem_filter.mp (hsub hp)
            exact shiftPow_pos (pow_pos (Nat.prime_of_mem_primeFactors hp_mem).pos _) hle
        _ ≤ m := Finset.sum_le_sum_of_subset hsub
    have hPmid_lo : (1 / 10 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (P_mid.card : ℝ) := by
      rw [card_primes_Ioc]
      have h23_fl : ⌊(2 * (n : ℝ)) / 3⌋₊ = 2 * n / 3 := by
        simpa [Nat.cast_mul] using floor_mul_div (2 * n) 3 (by omega)
      have h12_fl : ⌊(n : ℝ) / 2⌋₊ = n / 2 := floor_mul_div n 2 (by omega)
      rw [h23_fl] at h23
      rw [h12_fl] at h12
      have hlog23 : Real.log ((2 * n : ℝ) / 3) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog12_ge : (19 / 20 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / 2) := by
        rw [Real.log_div (by positivity) (by norm_num)]; linarith [Real.log_two_lt_d9]
      have h23_lo : (1 - 1 / 100 : ℝ) * (2 / 3 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
          (Nat.primeCounting (2 * n / 3) : ℝ) := by
        refine le_trans ?_ h23.1
        have hpos : 0 < Real.log ((2 * n : ℝ) / 3) := Real.log_pos (by
          have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
          linarith)
        rw [mul_assoc]; gcongr
        calc (2 / 3 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
            = ((2 * n : ℝ) / 3) / Real.log (n : ℝ) := by ring
          _ ≤ ((2 * n : ℝ) / 3) / Real.log ((2 * n : ℝ) / 3) := by gcongr
      have h12_hi : (Nat.primeCounting (n / 2) : ℝ) ≤
          (1 + 1 / 100 : ℝ) * (10 / 19 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
        refine le_trans h12.2 ?_
        rw [mul_assoc]; gcongr
        calc ((n : ℝ) / 2) / Real.log ((n : ℝ) / 2)
            ≤ ((n : ℝ) / 2) / ((19 / 20 : ℝ) * Real.log (n : ℝ)) := by gcongr
          _ = (10 / 19 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
      have hsub_cast : ((Nat.primeCounting (2 * n / 3) - Nat.primeCounting (n / 2) : ℕ) : ℝ) =
          (Nat.primeCounting (2 * n / 3) : ℝ) - (Nat.primeCounting (n / 2) : ℝ) :=
        Nat.cast_sub (Nat.monotone_primeCounting (by omega))
      rw [hsub_cast]; nlinarith
    have hc2_le : (c.factorization 2 : ℝ) ≤ Real.log (3 * n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
      have hpow_le : (2 : ℝ) ^ c.factorization 2 ≤ (3 * n : ℝ) := by
        exact_mod_cast le_trans (Nat.pow_factorization_choose_le (n := 2 * n) (k := n) (p := 2) (by omega))
          (by omega : 2 * n ≤ 3 * n)
      exact Real.log_le_log (by positivity) hpow_le
    have : (c.factorization 2 : ℝ) ≤ (m : ℝ) := by
      have hcardR : (P_mid.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_le_m
      linarith
    exact_mod_cast this
  -- Conclude using upper_bound_explicit'
  have hmD_le : m + D.card ≤ n := by
    have : ((m + D.card : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hmDR : ((m + D.card : ℕ) : ℝ) = (m : ℝ) + (D.card : ℝ) := by push_cast; rfl
      linarith
    exact_mod_cast this
  have hfn := upper_bound_explicit' (n := n) (by omega) h2_le_m hmD_le
  have hfnR : (f n : ℝ) ≤ 2 * (n : ℝ) + 2 * ((m : ℝ) + (D.card : ℝ)) := by exact_mod_cast hfn
  linarith
set_option maxHeartbeats 800000 in
private lemma eventually_lower_bound :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ) / Real.log (n : ℝ)) ≤ (f n : ℝ) - 2 * n := by
  refine ⟨1 / 15, by norm_num, ?_⟩
  have hpc_23 := (show Tendsto (fun n : ℕ => (2 * n : ℝ) / 3) atTop atTop from
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_div_const (by norm_num)).eventually
    (primeCounting_asymptotic_bounds (ε := 1 / 100) (by norm_num))
  have hpc_12 := (show Tendsto (fun n : ℕ => (n : ℝ) / 2) atTop atTop from
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)).eventually
    (primeCounting_asymptotic_bounds (ε := 1 / 100) (by norm_num))
  have hpc_35 := (show Tendsto (fun n : ℕ => (3 * n : ℝ) / 5) atTop atTop from
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_div_const (by norm_num)).eventually
    (primeCounting_asymptotic_bounds (ε := 1 / 100) (by norm_num))
  obtain ⟨C, _, hup⟩ := eventually_upper_bound
  have hlog_big := eventually_log_le_div (K := 8) (c := 1 / 1000) (by norm_num)
  have hlog_ge20 : ∀ᶠ n : ℕ in atTop, 20 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 20)
  filter_upwards [eventually_ge_atTop 100, hpc_23, hpc_12, hpc_35, hup, hlog_big, hlog_ge20]
    with n hn h23 h12 h35 hfn_up hlb hlg
  have hne : {m : ℕ | ∃ k, ∃ g : ℕ → ℕ, StrictMono g ∧
      n < g 0 ∧ g (k - 1) = m ∧ ∏ i < k, g i = n !}.Nonempty :=
    ⟨n !, 1, fun i => n ! + i, fun _ _ h => Nat.add_lt_add_left h (n !),
      by simp; exact Nat.lt_factorial_self (by omega),
      by simp,
      by change ∏ i ∈ Finset.range 1, (n ! + i) = n !; simp⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨A, hA_sub, hA_prod⟩ := exists_finset_of_mem_repr hmem
  let m := f n
  have hn_le_m : n ≤ m := by
    have hA_sub' : A ⊆ Finset.Ioc n m := hA_sub
    by_contra hlt; push Not at hlt
    have hempty : Finset.Ioc n m = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
    rw [hempty, Finset.subset_empty] at hA_sub'
    rw [hA_sub', Finset.prod_empty] at hA_prod
    have : 2 ≤ n ! := le_trans (by decide : 2 ≤ 2 !) (Nat.factorial_le (by omega))
    omega
  let B := Finset.Ioc n m \ A
  have hB_prod : (∏ b ∈ B, b) * (n ! * n !) = m ! := by
    have h1 : (∏ b ∈ B, b) * (∏ a ∈ A, a) = ∏ x ∈ Finset.Ioc n m, x := Finset.prod_sdiff hA_sub
    rw [hA_prod] at h1
    have h2 : (∏ x ∈ Finset.Ioc n m, x) * n ! = m ! := prod_Ioc_eq_div_factorial hn_le_m
    calc (∏ b ∈ B, b) * (n ! * n !) = (∏ b ∈ B, b) * n ! * n ! := by ring
      _ = (∏ x ∈ Finset.Ioc n m, x) * n ! := by rw [h1]
      _ = m ! := h2
  have hB_ne_zero : ∏ b ∈ B, b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hB_prod; exact Nat.factorial_ne_zero m hB_prod.symm
  have hprime_bound : ∀ hi : ℕ, 3 * hi ≤ m → m < 5 * (n / 2 + 1) →
      ((Finset.Ioc (n / 2) hi).filter Nat.Prime).card ≤
        (∏ b ∈ B, b).factorization 2 + (∏ b ∈ B, b).factorization 3 := by
    intro hi h3hi hm5
    let P := (Finset.Ioc (n / 2) hi).filter Nat.Prime
    have hex : ∀ p ∈ P, ∃ b ∈ B, p ∣ b := by
      intro p hp
      have ⟨hp_Ioc, hp_prime⟩ := Finset.mem_filter.mp hp
      have ⟨hp_gt, hp_le⟩ := Finset.mem_Ioc.mp hp_Ioc
      have hm_fac : 3 ≤ (m !).factorization p := by
        have h1 : 3 ≤ m / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by omega)
        have h2 : m / p ≤ (m !).factorization p := by
          rw [Nat.factorization_factorial hp_prime (Nat.lt_succ_self (Nat.log p m))]
          have hlog1 : 1 ≤ Nat.log p m :=
            Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using (by omega : p ≤ m))
          simpa using Finset.single_le_sum (fun i _ => Nat.zero_le (m / p ^ i))
            (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog1⟩)
        omega
      have hn_fac : (n !).factorization p ≤ 1 := by
        rw [Nat.factorization_factorial hp_prime (Nat.lt_succ_self (Nat.log p n))]
        have hlog : Nat.log p n < 2 :=
          (Nat.log_lt_iff_lt_pow hp_prime.one_lt (by omega)).mpr (by nlinarith)
        by_cases h0 : Nat.log p n = 0
        · simp [h0]
        · have h1 : Nat.log p n = 1 := by omega
          simp [h1]
          have : n / p < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
      have hB_fac : 1 ≤ (∏ b ∈ B, b).factorization p := by
        have hfe := congrArg (fun x => x.factorization p) hB_prod
        simp only [Nat.factorization_mul hB_ne_zero
            (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
          Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n),
          Finsupp.add_apply] at hfe
        omega
      have hp_dvd : p ∣ ∏ b ∈ B, b :=
        (hp_prime.dvd_iff_one_le_factorization hB_ne_zero).mpr hB_fac
      have hex_dvd : ∀ s : Finset ℕ, p ∣ ∏ b ∈ s, b → ∃ b ∈ s, p ∣ b := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hp_prime.ne_one
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro h
          rcases hp_prime.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨b, hb, hbp⟩ := ih h2
            exact ⟨b, Finset.mem_insert_of_mem hb, hbp⟩
      exact hex_dvd B hp_dvd
    let bp : ℕ → ℕ := fun p => if h : p ∈ P then (hex p h).choose else 0
    have hbp_mem : ∀ p ∈ P, bp p ∈ B := fun p hp => by
      simp only [bp, dite_eq_left hp]; exact (hex p hp).choose_spec.1
    have hbp_dvd : ∀ p ∈ P, p ∣ bp p := fun p hp => by
      simp only [bp, dite_eq_left hp]; exact (hex p hp).choose_spec.2
    have hbp_eq : ∀ p ∈ P, bp p = 2 * p ∨ bp p = 3 * p ∨ bp p = 4 * p := by
      intro p hp
      have ⟨hp_gt, hp_le⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hmem := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp (hbp_mem p hp)).1
      obtain ⟨k, hk⟩ := hbp_dvd p hp
      rw [hk] at hmem
      have hk_gt : 1 < k := by
        have h3p : 3 * p ≤ m := by omega
        have hp_lt_n : p < n := by omega
        by_contra hle
        have hk1 : k ≤ 1 := by omega
        have hpk : p * k ≤ p * 1 := Nat.mul_le_mul_left p hk1
        omega
      have hk_lt : k < 5 := by
        have h5 : 5 * (n / 2 + 1) ≤ 5 * p := by omega
        nlinarith
      interval_cases k
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    have hbp_inj : Set.InjOn bp P := by
      intro p1 hp1 p2 hp2 heq
      have h2 := hbp_eq p2 hp2
      have hp1_prime := (Finset.mem_filter.mp hp1).2
      have hp2_prime := (Finset.mem_filter.mp hp2).2
      have hp1_gt : 4 < p1 := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1; omega
      have hdvd : p1 ∣ bp p2 := heq ▸ hbp_dvd p1 hp1
      rcases h2 with h2 | h2 | h2 <;> rw [h2] at hdvd
      · rcases hp1_prime.dvd_mul.mp hdvd with h | h
        · have := Nat.le_of_dvd (by omega) h; omega
        · exact (Nat.prime_dvd_prime_iff_eq hp1_prime hp2_prime).mp h
      · rcases hp1_prime.dvd_mul.mp hdvd with h | h
        · have := Nat.le_of_dvd (by omega) h; omega
        · exact (Nat.prime_dvd_prime_iff_eq hp1_prime hp2_prime).mp h
      · rcases hp1_prime.dvd_mul.mp hdvd with h | h
        · have := Nat.le_of_dvd (by omega) h; omega
        · exact (Nat.prime_dvd_prime_iff_eq hp1_prime hp2_prime).mp h
    let S2 := B.filter (fun b => 2 ∣ b)
    let S3 := B.filter (fun b => 3 ∣ b)
    have himg_sub : P.image bp ⊆ S2 ∪ S3 := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      rw [Finset.mem_union]
      rcases hbp_eq p hp with h | h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hbp_mem p hp, ⟨p, h⟩⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hbp_mem p hp, ⟨p, h⟩⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hbp_mem p hp, ⟨2 * p, by linarith⟩⟩)
    have hS_le : ∀ q : ℕ, q.Prime →
        (B.filter (fun b => q ∣ b)).card ≤ (∏ b ∈ B, b).factorization q := by
      intro q hq
      have hfac : ∀ s : Finset ℕ, (∏ b ∈ s, b) ≠ 0 → (∏ b ∈ s, b).factorization q = ∑ b ∈ s, b.factorization q := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hne
          rw [Finset.prod_insert ha] at hne ⊢
          have ha0 : a ≠ 0 := left_ne_zero_of_mul hne
          have hs0 : ∏ b ∈ s, b ≠ 0 := right_ne_zero_of_mul hne
          rw [Nat.factorization_mul ha0 hs0, Finsupp.add_apply, ih hs0, Finset.sum_insert ha]
      rw [hfac B hB_ne_zero, Finset.card_eq_sum_ones]
      calc ∑ b ∈ B.filter (fun b => q ∣ b), 1
          ≤ ∑ b ∈ B.filter (fun b => q ∣ b), b.factorization q :=
            Finset.sum_le_sum fun b hb =>
              (hq.dvd_iff_one_le_factorization (fun h0 =>
                hB_ne_zero (Finset.prod_eq_zero (Finset.mem_filter.mp hb).1 h0))).mp
                (Finset.mem_filter.mp hb).2
        _ ≤ ∑ b ∈ B, b.factorization q :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc P.card = (P.image bp).card := (Finset.card_image_of_injOn hbp_inj).symm
      _ ≤ (S2 ∪ S3).card := Finset.card_le_card himg_sub
      _ ≤ S2.card + S3.card := Finset.card_union_le _ _
      _ ≤ (∏ b ∈ B, b).factorization 2 + (∏ b ∈ B, b).factorization 3 :=
          Nat.add_le_add (hS_le 2 Nat.prime_two) (hS_le 3 Nat.prime_three)
  by_contra hlt
  push Not at hlt
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hpos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (by positivity) hlog_pos
  by_cases hm_ge : 2 * n ≤ m
  · let d := m - 2 * n
    have hm_eq : m = 2 * n + d := by omega
    have hd_lt : (d : ℝ) < (1 / 15 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      have : (d : ℝ) = (m : ℝ) - 2 * n := by exact_mod_cast (by omega : m - 2 * n = d)
      linarith
    have hm5 : m < 5 * (n / 2 + 1) := by
      have hdn : (d : ℝ) ≤ (n : ℝ) / 10 := by
        calc (d : ℝ) ≤ (1 / 15 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := hd_lt.le
          _ ≤ (1 / 15 : ℝ) * ((n : ℝ) / 1) := by gcongr; linarith
          _ ≤ (n : ℝ) / 10 := by linarith
      have hdn' : 10 * d ≤ n := by exact_mod_cast (by linarith : (10 * d : ℝ) ≤ n)
      omega
    have hpb := hprime_bound (2 * n / 3) (by omega) hm5
    have hfac_split : ∀ q : ℕ, q.Prime →
        (∏ b ∈ B, b).factorization q =
          ((2 * n).choose n).factorization q + ((m !).factorization q - ((2 * n)!).factorization q) := by
      intro q _
      have hchoose : (2 * n).choose n * n ! * n ! = (2 * n)! := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
        simpa [show 2 * n - n = n by omega] using this
      have hc0 : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
      have h1 := congrArg (fun x => x.factorization q) hB_prod
      have h2 := congrArg (fun x => x.factorization q) hchoose
      simp only [Nat.factorization_mul hB_ne_zero
          (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
        Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n),
        Nat.factorization_mul hc0 (Nat.factorial_ne_zero n),
        Nat.factorization_mul (mul_ne_zero hc0 (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
        Finsupp.add_apply] at h1 h2
      have hle := factorization_factorial_mono hm_ge q
      omega
    have hv2 : (∏ b ∈ B, b).factorization 2 ≤ d + 2 * Nat.log 2 m := by
      rw [hfac_split 2 Nat.prime_two]
      have h1 : ((2 * n).choose n).factorization 2 ≤ Nat.log 2 (2 * n) := Nat.factorization_choose_le_log
      have h2 : (m !).factorization 2 - ((2 * n)!).factorization 2 ≤ d + Nat.log 2 m := by
        simpa [hm_eq] using factorization_factorial_sub_le (p := 2) (a := 2 * n) (d := d) Nat.prime_two
      have h3 : Nat.log 2 (2 * n) ≤ Nat.log 2 m := Nat.log_mono_right hm_ge
      omega
    have hv3 : (∏ b ∈ B, b).factorization 3 ≤ d / 2 + 2 * Nat.log 2 m := by
      rw [hfac_split 3 Nat.prime_three]
      have h1 : ((2 * n).choose n).factorization 3 ≤ Nat.log 3 (2 * n) := Nat.factorization_choose_le_log
      have h2 : (m !).factorization 3 - ((2 * n)!).factorization 3 ≤ d / 2 + Nat.log 3 m := by
        simpa [hm_eq] using factorization_factorial_sub_le (p := 3) (a := 2 * n) (d := d) Nat.prime_three
      have h3 : Nat.log 3 (2 * n) ≤ Nat.log 2 m :=
        le_trans (Nat.log_anti_left (by omega) (by omega)) (Nat.log_mono_right hm_ge)
      have h4 : Nat.log 3 m ≤ Nat.log 2 m := Nat.log_anti_left (by omega) (by omega)
      omega
    have hlog2m_le : (Nat.log 2 m : ℝ) ≤ Real.log (3 * n : ℝ) / Real.log 2 := by
      have hm_le_3n : (m : ℝ) ≤ 3 * n := by
        have hm_eqR : (m : ℝ) = 2 * (n : ℝ) + (d : ℝ) := by exact_mod_cast hm_eq
        have hdn : (d : ℝ) ≤ n := by
          have : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := div_le_self (by positivity) (by linarith)
          linarith
        linarith
      rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
      have hpow_le : (2 : ℝ) ^ Nat.log 2 m ≤ (3 * n : ℝ) :=
        le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)) hm_le_3n
      exact Real.log_le_log (by positivity) hpow_le
    have hrhs_le : (((Finset.Ioc (n / 2) (2 * n / 3)).filter Nat.Prime).card : ℝ) ≤
        (3 / 2 : ℝ) * d + 4 * (Real.log (3 * n : ℝ) / Real.log 2) := by
      have hle : ((Finset.Ioc (n / 2) (2 * n / 3)).filter Nat.Prime).card ≤
          d + d / 2 + 4 * Nat.log 2 m := by omega
      have hleR : (((Finset.Ioc (n / 2) (2 * n / 3)).filter Nat.Prime).card : ℝ) ≤
          (d : ℝ) + (d / 2 : ℕ) + 4 * (Nat.log 2 m : ℝ) := by exact_mod_cast hle
      have hd2 : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self d 2
      linarith
    rw [card_primes_Ioc] at hrhs_le
    have h23_fl : ⌊(2 * (n : ℝ)) / 3⌋₊ = 2 * n / 3 := by
      simpa [Nat.cast_mul] using floor_mul_div (2 * n) 3 (by omega)
    have h12_fl : ⌊(n : ℝ) / 2⌋₊ = n / 2 := floor_mul_div n 2 (by omega)
    rw [h23_fl] at h23
    rw [h12_fl] at h12
    have hlog23 : Real.log ((2 * n : ℝ) / 3) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog12_ge : (19 / 20 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / 2) := by
      rw [Real.log_div (ne_of_gt (by positivity : (0 : ℝ) < n)) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    have hpc_23_lo : (1 - 1 / 100 : ℝ) * (2 / 3 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (Nat.primeCounting (2 * n / 3) : ℝ) := by
      refine le_trans ?_ h23.1
      have : 0 < Real.log ((2 * n : ℝ) / 3) := Real.log_pos (by
        have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      rw [mul_assoc]; gcongr
      calc (2 / 3 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
          = ((2 * n : ℝ) / 3) / Real.log (n : ℝ) := by ring
        _ ≤ ((2 * n : ℝ) / 3) / Real.log ((2 * n : ℝ) / 3) := by gcongr
    have hpc_12_hi : (Nat.primeCounting (n / 2) : ℝ) ≤
        (1 + 1 / 100 : ℝ) * (10 / 19 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      refine le_trans h12.2 ?_
      rw [mul_assoc]; gcongr
      calc ((n : ℝ) / 2) / Real.log ((n : ℝ) / 2)
          ≤ ((n : ℝ) / 2) / ((19 / 20 : ℝ) * Real.log (n : ℝ)) := by gcongr
        _ = (10 / 19 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have hsub_cast : ((Nat.primeCounting (2 * n / 3) - Nat.primeCounting (n / 2) : ℕ) : ℝ) =
        (Nat.primeCounting (2 * n / 3) : ℝ) - (Nat.primeCounting (n / 2) : ℝ) :=
      Nat.cast_sub (Nat.monotone_primeCounting (by omega))
    rw [hsub_cast] at hrhs_le
    nlinarith
  · have hr_pos : m < 2 * n := by omega
    have hchoose_ge : (∏ x ∈ Finset.Ioc m (2 * n), x) ≤ (2 * n).choose n := by
      have h1 : (∏ x ∈ Finset.Ioc m (2 * n), x) * m ! = (2 * n)! :=
        prod_Ioc_eq_div_factorial hr_pos.le
      have h2 : (2 * n).choose n * n ! * n ! = (2 * n)! := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
        simpa [show 2 * n - n = n by omega] using this
      have h3 : n ! * n ! ≤ m ! := by
        rw [← hB_prod]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hB_ne_zero)
      have h4 : (∏ x ∈ Finset.Ioc m (2 * n), x) * (n ! * n !) ≤ (2 * n).choose n * (n ! * n !) :=
        calc (∏ x ∈ Finset.Ioc m (2 * n), x) * (n ! * n !)
            ≤ (∏ x ∈ Finset.Ioc m (2 * n), x) * m ! := Nat.mul_le_mul_left _ h3
          _ = (2 * n)! := h1
          _ = (2 * n).choose n * (n ! * n !) := by linarith
      exact Nat.le_of_mul_le_mul_right h4 (mul_pos (Nat.factorial_pos n) (Nat.factorial_pos n))
    have hn_pow_le : n ^ (2 * n - m) ≤ 4 ^ n := by
      have h1 : n ^ (2 * n - m) ≤ ∏ x ∈ Finset.Ioc m (2 * n), x :=
        calc n ^ (2 * n - m) = ∏ _x ∈ Finset.Ioc m (2 * n), n := by
                rw [Finset.prod_const, Nat.card_Ioc]
          _ ≤ ∏ x ∈ Finset.Ioc m (2 * n), x :=
                Finset.prod_le_prod (fun x hx => le_trans hn_le_m (Finset.mem_Ioc.mp hx).1.le)
      have h2 : (2 * n).choose n ≤ 4 ^ n :=
        calc (2 * n).choose n ≤ ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k :=
              Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
          _ = 4 ^ n := by rw [pow_mul]; norm_num
      exact h1.trans (hchoose_ge.trans h2)
    have hr_le : 2 * n - m ≤ n / 5 := by
      have hlog : ((2 * n - m : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 4 := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ (2 * n - m))
          (by exact_mod_cast hn_pow_le : (n : ℝ) ^ (2 * n - m) ≤ (4 : ℝ) ^ n)
        simpa [Real.log_pow] using this
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have h20 : ((2 * n - m : ℕ) : ℝ) * 20 ≤ (n : ℝ) * 2 := by
        calc ((2 * n - m : ℕ) : ℝ) * 20
            ≤ ((2 * n - m : ℕ) : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)
          _ ≤ (n : ℝ) * Real.log 4 := hlog
          _ ≤ (n : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg _)
      have h5 : 5 * (2 * n - m) ≤ n := by
        have h5' : ((2 * n - m : ℕ) : ℝ) * 5 ≤ (n : ℝ) := by linarith
        have h5nat : (2 * n - m) * 5 ≤ n := by exact_mod_cast h5'
        omega
      omega
    have hpb := hprime_bound (3 * n / 5) (by omega) (by omega)
    have hv_le : ∀ q : ℕ, q.Prime → (∏ b ∈ B, b).factorization q ≤ Nat.log 2 (2 * n) := by
      intro q hq
      have h1 := congrArg (fun x => x.factorization q) hB_prod
      have hchoose : (2 * n).choose n * n ! * n ! = (2 * n)! := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
        simpa [show 2 * n - n = n by omega] using this
      have hc0 : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
      have h2 := congrArg (fun x => x.factorization q) hchoose
      simp only [Nat.factorization_mul hB_ne_zero
          (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
        Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n),
        Nat.factorization_mul hc0 (Nat.factorial_ne_zero n),
        Nat.factorization_mul (mul_ne_zero hc0 (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
        Finsupp.add_apply] at h1 h2
      have hle := factorization_factorial_mono hr_pos.le q
      have hcle : (∏ b ∈ B, b).factorization q ≤ ((2 * n).choose n).factorization q := by omega
      exact hcle.trans (Nat.factorization_choose_le_log.trans (Nat.log_anti_left (by omega) hq.two_le))
    have hrhs_le : (((Finset.Ioc (n / 2) (3 * n / 5)).filter Nat.Prime).card : ℝ) ≤
        2 * (Real.log (3 * n : ℝ) / Real.log 2) := by
      have hle : ((Finset.Ioc (n / 2) (3 * n / 5)).filter Nat.Prime).card ≤ 2 * Nat.log 2 (2 * n) := by
        have h1 := hv_le 2 Nat.prime_two
        have h2 := hv_le 3 Nat.prime_three
        omega
      have hlog_le : (Nat.log 2 (2 * n) : ℝ) ≤ Real.log (3 * n : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
        have hpow_le : (2 : ℝ) ^ Nat.log 2 (2 * n) ≤ (3 * n : ℝ) := by
          exact_mod_cast le_trans (Nat.pow_log_le_self 2 (by omega : 2 * n ≠ 0)) (by omega : 2 * n ≤ 3 * n)
        exact Real.log_le_log (by positivity) hpow_le
      calc (((Finset.Ioc (n / 2) (3 * n / 5)).filter Nat.Prime).card : ℝ)
          ≤ 2 * (Nat.log 2 (2 * n) : ℝ) := by exact_mod_cast hle
        _ ≤ 2 * (Real.log (3 * n : ℝ) / Real.log 2) := by linarith
    rw [card_primes_Ioc] at hrhs_le
    have h35_fl : ⌊(3 * (n : ℝ)) / 5⌋₊ = 3 * n / 5 := by
      simpa [Nat.cast_mul] using floor_mul_div (3 * n) 5 (by omega)
    have h12_fl : ⌊(n : ℝ) / 2⌋₊ = n / 2 := floor_mul_div n 2 (by omega)
    rw [h35_fl] at h35
    rw [h12_fl] at h12
    have hlog35 : Real.log ((3 * n : ℝ) / 5) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog12_ge : (19 / 20 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / 2) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Real.log_div hn0 (by norm_num)]
      linarith only [Real.log_two_lt_d9, hlg]
    have hpc_35_lo : (1 - 1 / 100 : ℝ) * (3 / 5 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤
        (Nat.primeCounting (3 * n / 5) : ℝ) := by
      refine le_trans ?_ h35.1
      have hlog35_pos : 0 < Real.log ((3 * n : ℝ) / 5) := Real.log_pos (by
        have hnR : (100 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith only [hnR])
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc (3 / 5 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))
          = ((3 * n : ℝ) / 5) / Real.log (n : ℝ) := by ring
        _ ≤ ((3 * n : ℝ) / 5) / Real.log ((3 * n : ℝ) / 5) :=
            div_le_div_of_nonneg_left (by positivity) hlog35_pos hlog35
    have hpc_12_hi : (Nat.primeCounting (n / 2) : ℝ) ≤
        (1 + 1 / 100 : ℝ) * (10 / 19 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      refine le_trans h12.2 ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc ((n : ℝ) / 2) / Real.log ((n : ℝ) / 2)
          ≤ ((n : ℝ) / 2) / ((19 / 20 : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) hlog_pos) hlog12_ge
        _ = (10 / 19 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have hsub_cast : ((Nat.primeCounting (3 * n / 5) - Nat.primeCounting (n / 2) : ℕ) : ℝ) =
        (Nat.primeCounting (3 * n / 5) : ℝ) - (Nat.primeCounting (n / 2) : ℝ) :=
      Nat.cast_sub (Nat.monotone_primeCounting (by omega))
    rw [hsub_cast] at hrhs_le
    have hdiff_lo : ((1 - 1 / 100 : ℝ) * (3 / 5 : ℝ) - (1 + 1 / 100 : ℝ) * (10 / 19 : ℝ)) *
        ((n : ℝ) / Real.log (n : ℝ)) ≤
        (Nat.primeCounting (3 * n / 5) : ℝ) - (Nat.primeCounting (n / 2) : ℝ) := by
      rw [sub_mul]
      exact sub_le_sub hpc_35_lo hpc_12_hi
    have hcoef_gt : (1 / 100 : ℝ) < (1 - 1 / 100 : ℝ) * (3 / 5 : ℝ) - (1 + 1 / 100 : ℝ) * (10 / 19 : ℝ) := by
      norm_num
    have hlo_lt : (1 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) <
        ((1 - 1 / 100 : ℝ) * (3 / 5 : ℝ) - (1 + 1 / 100 : ℝ) * (10 / 19 : ℝ)) *
        ((n : ℝ) / Real.log (n : ℝ)) :=
      mul_lt_mul_of_pos_right hcoef_gt hpos
    have hbad : (1 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) <
        2 * (Real.log (3 * n : ℝ) / Real.log 2) :=
      lt_of_lt_of_le hlo_lt (le_trans hdiff_lo hrhs_le)
    have hgood : 2 * (Real.log (3 * n : ℝ) / Real.log 2) ≤
        (1 / 100 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (3 * n : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by
          have hnR : (100 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith only [hnR])) (Real.log_nonneg (by norm_num))
      exact le_trans (by linarith only [hlog_nn]) (le_trans hlb (by
        exact mul_le_mul_of_nonneg_right (by norm_num) hpos.le))
    exact not_lt_of_ge hgood hbad

/-- `f n - 2 * n = θ (n / log n)`. This is proved in [EGS82]. -/
theorem erdos_390.variants.theta :
    (fun n => f n - 2 * n : ℕ → ℝ) =Θ[atTop] (fun n => n / log (n : ℝ)) := by
  obtain ⟨c, hc_pos, hlo⟩ := eventually_lower_bound
  obtain ⟨C, hC_pos, hhi⟩ := eventually_upper_bound
  constructor
  · refine IsBigO.of_bound C ?_
    filter_upwards [hlo, hhi, eventually_ge_atTop 3] with n h1 h2 hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (by positivity) hlog_pos
    have hnn : 0 ≤ (f n : ℝ) - 2 * n := le_trans (by positivity) h1
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpos.le]
    exact h2
  · refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [hlo, eventually_ge_atTop 3] with n h1 hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (by positivity) hlog_pos
    have hnn : 0 ≤ (f n : ℝ) - 2 * n := le_trans (by positivity) h1
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hnn]
    calc (n : ℝ) / Real.log (n : ℝ)
        = c⁻¹ * (c * ((n : ℝ) / Real.log (n : ℝ))) := by field_simp
      _ ≤ c⁻¹ * ((f n : ℝ) - 2 * n) := by gcongr

end Erdos390
