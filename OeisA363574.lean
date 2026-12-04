module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

/-!
# Dyadic and Modulo-4 Logarithmic Congruences for the Jacobi-Theta Bilateral Generating Function

We resolve in the affirmative Conjectures (1) and (2) of Paul D. Hanna (OEIS A363574, June 10,
2023, and paired entry OEIS A363568, June 11, 2023) on the unique integral formal power series
`A(x) = ∑_{n ≥ 0} a(n) x^n ∈ ℤ[[x]]` satisfying the formal bilateral identity
`θ_4(x) = ∑_{n ∈ ℤ} x^n (2 A(x) - x^n)^(n - 1)`, where `θ_4(x) = ∑_{n ∈ ℤ} (-1)^n x^(n^2)`.
Specifically, for every `n ≥ 1`, the logarithmic coefficient `L(n) = [x^n / n] log(A(x))` lies in
`ℤ`, satisfies `L(n) ≡ 0 (mod 2)`, and satisfies `L(n) ≡ 2 (mod 4)` if and only if `n` is a square
or twice a square (OEIS A028982).

We further establish: (i) the universal bilateral vanishing identity
`0 = ∑_{n ∈ ℤ} x^n (B(x) - x^n)^n` for all `B ∈ ℚ[[x]]` with `B(0) ≠ 0` and all five companion
bilateral formulas (2)–(6) of OEIS A363574; (ii) an unconditional modulo-8 collapse of the
bilateral operator onto Jacobi's triangular cube series
`J(q) = ∑_{m ≥ 0} (-1)^m (2m+1) q^(m(m+1)/2)`
and Gauss's triangular series `ψ(q) = ∑_{m ≥ 0} q^(m(m+1)/2)`, together with the exact solvability
criterion `F ∈ 1 + 2 x ℤ[[x]]`; (iii) self-contained formal proofs of Jacobi's cube product
identity `J(q) = ∏_{k ≥ 1} (1 - q^k)^3`, Gauss's product identity for `ψ(q)`, and Jacobi's triple
product identity for `θ_4(q)`; (iv) exact modulo-4 formulas for `a(2k)` and `a(2k+1)` via
3-colored partitions `p_3(k)` (OEIS A000716); (v) exact Euler-product exponent congruences
`e_k ≡ 2 (mod 4)` and `e_{2k} ≡ 0 (mod 2)` for all odd `k ≥ 1`; and (vi) a universal 4-adic
deformation theorem for `F = θ_4 + 4 H`, including the Jacobi `θ_3` specialization.
-/

namespace OeisA363574

/-! ## Public definitions -/

/-- The formal indeterminate `x` in the field `LaurentSeries ℚ` of formal Laurent series over
`ℚ`. -/
noncomputable def laurentX : LaurentSeries ℚ :=
  HahnSeries.single 1 1

/-- Canonical embedding of an integral formal power series `A ∈ ℤ[[x]]` into `LaurentSeries ℚ`. -/
noncomputable def toLaurentQ (A : PowerSeries ℤ) : LaurentSeries ℚ :=
  ((PowerSeries.map (Int.castRingHom ℚ) A : PowerSeries ℚ) : LaurentSeries ℚ)

/-- Formal coefficient-wise convergence of a `ℤ`-indexed family `f` in `LaurentSeries ℚ` to a
limit series `S`: at every integer exponent `k`, only finitely many indices `n : ℤ` have nonzero
`x^k`-coefficient and their finite sum equals `S.coeff k`. -/
def HasFormalBilateralSum (f : ℤ → LaurentSeries ℚ) (S : LaurentSeries ℚ) : Prop :=
  ∀ k : ℤ, ∃ F : Finset ℤ,
    (∀ n : ℤ, n ∉ F → (f n).coeff k = 0) ∧ (∑ n ∈ F, (f n).coeff k) = S.coeff k

/-- The `n`-th summand `(-1)^n * x^(n^2)` of Jacobi's theta series `θ_4(x)` in
`LaurentSeries ℚ`. -/
noncomputable def theta4Term (n : ℤ) : LaurentSeries ℚ :=
  (-1 : ℚ) ^ n * laurentX ^ (n ^ 2)

/-- The `n`-th summand `x^(n^2)` of Jacobi's theta series `θ_3(x)` in `LaurentSeries ℚ`. -/
noncomputable def theta3Term (n : ℤ) : LaurentSeries ℚ :=
  laurentX ^ (n ^ 2)

/-- The `n`-th bilateral summand `x^n * (2 * A(x) - x^n)^(n - 1)` (`n : ℤ`) in the field
`LaurentSeries ℚ`, using genuine integer-exponent powers. -/
noncomputable def bilateralSummand (A : PowerSeries ℤ) (n : ℤ) : LaurentSeries ℚ :=
  laurentX ^ n * (2 * toLaurentQ A - laurentX ^ n) ^ (n - 1)

/-- `A ∈ ℤ[[x]]` solves the general bilateral equation
`F(x) = ∑_{n ∈ ℤ} x^n * (2 * A(x) - x^n)^(n - 1)` for a target series `F ∈ ℤ[[x]]`. -/
def SatisfiesBilateralEq (F A : PowerSeries ℤ) : Prop :=
  HasFormalBilateralSum (bilateralSummand A) (toLaurentQ F)

/-- `A ∈ ℤ[[x]]` solves the defining bilateral equation of OEIS A363574,
`θ_4(x) = ∑_{n ∈ ℤ} x^n * (2 * A(x) - x^n)^(n - 1)`. -/
def SatisfiesTheta4Eq (A : PowerSeries ℤ) : Prop :=
  ∃ S : LaurentSeries ℚ,
    HasFormalBilateralSum theta4Term S ∧ HasFormalBilateralSum (bilateralSummand A) S

/-- `A ∈ ℤ[[x]]` solves the Jacobi-`θ_3` bilateral equation
`θ_3(x) = ∑_{n ∈ ℤ} x^n * (2 * A(x) - x^n)^(n - 1)`. -/
def SatisfiesTheta3Eq (A : PowerSeries ℤ) : Prop :=
  ∃ S : LaurentSeries ℚ,
    HasFormalBilateralSum theta3Term S ∧ HasFormalBilateralSum (bilateralSummand A) S

/-- The `n`-th coefficient `[x^n] log(A(x))` of the formal Mercator logarithm
`log(A(x)) = ∑_{k ≥ 1} (-1)^(k - 1) * (A(x) - 1)^k / k` over `ℚ`. -/
noncomputable def formalLogCoeff (A : PowerSeries ℤ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n,
    (-1 : ℚ) ^ (k - 1) / (k : ℚ) *
      PowerSeries.coeff n ((PowerSeries.map (Int.castRingHom ℚ) A - 1) ^ k)

/-- The formal exponential `exp(L(x)) = ∑_{k ≥ 0} L(x)^k / k!` in `PowerSeries ℚ` for series `L`
with zero constant term. -/
noncomputable def formalExpQ (L : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), (1 / (k.factorial : ℚ)) * PowerSeries.coeff n (L ^ k)

/-- `L ∈ ℚ[[x]]` with `L(0) = 0` solves the defining logarithmic bilateral equation of paired
entry OEIS A363568, `θ_4(x) = ∑_{n ∈ ℤ} x^n * (2 * exp(L(x)) - x^n)^(n - 1)`. -/
def SatisfiesA363568Eq (L : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff L = 0 ∧
    ∃ S : LaurentSeries ℚ,
      HasFormalBilateralSum theta4Term S ∧
        HasFormalBilateralSum
          (fun n : ℤ =>
            laurentX ^ n * (2 * (formalExpQ L : LaurentSeries ℚ) - laurentX ^ n) ^ (n - 1))
          S

/-- Positive elements of OEIS A028982: integers of the form `k^2` or `2 * k^2` with `k ≥ 1`. -/
def IsSquareOrTwiceSquare (n : ℕ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ n = k ^ 2) ∨ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * k ^ 2

/-- Jacobi's theta series `θ_4(x) = 1 + 2 * ∑_{k ≥ 1} (-1)^k * x^(k^2)` in `PowerSeries ℤ`. -/
noncomputable def theta4Series : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    if d = 0 then 1
    else ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 * (-1 : ℤ) ^ k else 0

/-- Jacobi's theta series `θ_3(x) = 1 + 2 * ∑_{k ≥ 1} x^(k^2)` in `PowerSeries ℤ`. -/
noncomputable def theta3Series : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    if d = 0 then 1
    else ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 else 0

/-- Jacobi's triangular cube series `J(q) = ∑_{m ≥ 0} (-1)^m * (2*m + 1) * q^(m*(m + 1)/2)` in
`PowerSeries ℤ`. -/
noncomputable def jacobiCube : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ m ∈ Finset.range (d + 1),
      if m * (m + 1) / 2 = d then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0

/-- Gauss's triangular-number theta series `ψ(q) = ∑_{m ≥ 0} q^(m*(m + 1)/2)` in
`PowerSeries ℤ`. -/
noncomputable def gaussPsi : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ m ∈ Finset.range (d + 1), if m * (m + 1) / 2 = d then 1 else 0

/-- Dilation `f(x) ↦ f(x^s)` (`s ≥ 1`) on `PowerSeries ℤ`. -/
noncomputable def stretchSeries (s : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if s ∣ d then PowerSeries.coeff (d / s) f else 0

/-- The modulo-4 remainder series `R(x) = 1 + 2 * ∑_{k ≥ 1} x^(k^2) + 2 * ∑_{m ≥ 1} x^(2*m*(m+1))`
governing `A(x) * J(x^2)` modulo `4`. -/
noncomputable def modFourRemainder : PowerSeries ℤ :=
  1 + 2 * PowerSeries.mk (fun d => ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then (1 : ℤ) else 0) +
    2 * PowerSeries.mk (fun d => ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0)

/-- The integral logarithmic-derivative coefficient `L_A(n) = [x^n] (x * A'(x) / A(x))` for
`A ∈ ℤ[[x]]` with unit constant term `1`. -/
noncomputable def logDerivCoeff (A : PowerSeries ℤ) (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (PowerSeries.X * PowerSeries.derivative ℤ A * PowerSeries.invOfUnit A 1)

/-- The 3-colored partition number `p_3(k) = [q^k] ∏_{j ≥ 1} (1 - q^j)^(-3)` (OEIS A000716),
expressed via `[q^k] J(q)^(-1)`. -/
noncomputable def threeColorPart (k : ℕ) : ℤ :=
  PowerSeries.coeff k (PowerSeries.invOfUnit jacobiCube 1)

/-- The `k`-th Euler-product factor `(1 - x^k)^(-e)` in `PowerSeries ℤ` for `k ≥ 1` and `e : ℤ`. -/
noncomputable def eulerFactor (k : ℕ) (e : ℤ) : PowerSeries ℤ :=
  match e with
  | Int.ofNat m => PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1 ^ m
  | Int.negSucc m => (1 - PowerSeries.X ^ k) ^ (m + 1)

/-! ## Section 1: Basic formal power series and Laurent series infrastructure -/

private lemma hasFormalBilateralSum_unique {f : ℤ → LaurentSeries ℚ} {S₁ S₂ : LaurentSeries ℚ}
    (h₁ : HasFormalBilateralSum f S₁) (h₂ : HasFormalBilateralSum f S₂) : S₁ = S₂ := by
  ext k
  obtain ⟨F₁, hF₁, hs₁⟩ := h₁ k
  obtain ⟨F₂, hF₂, hs₂⟩ := h₂ k
  have hu₁ : (∑ n ∈ F₁ ∪ F₂, (f n).coeff k) = ∑ n ∈ F₁, (f n).coeff k :=
    (Finset.sum_subset Finset.subset_union_left (fun n _ hn => hF₁ n hn)).symm
  have hu₂ : (∑ n ∈ F₁ ∪ F₂, (f n).coeff k) = ∑ n ∈ F₂, (f n).coeff k :=
    (Finset.sum_subset Finset.subset_union_right (fun n _ hn => hF₂ n hn)).symm
  rw [← hs₁, ← hu₁, hu₂, hs₂]

private lemma hasFormalBilateralSum_sum_eq {f : ℤ → LaurentSeries ℚ} {S : LaurentSeries ℚ}
    (hf : HasFormalBilateralSum f S) (k : ℤ) (G : Finset ℤ)
    (hG : ∀ n : ℤ, n ∉ G → (f n).coeff k = 0) :
    (∑ n ∈ G, (f n).coeff k) = S.coeff k := by
  obtain ⟨F, hF, hs⟩ := hf k
  have hu₁ : (∑ n ∈ F ∪ G, (f n).coeff k) = ∑ n ∈ F, (f n).coeff k :=
    (Finset.sum_subset Finset.subset_union_left (fun n _ hn => hF n hn)).symm
  have hu₂ : (∑ n ∈ F ∪ G, (f n).coeff k) = ∑ n ∈ G, (f n).coeff k :=
    (Finset.sum_subset Finset.subset_union_right (fun n _ hn => hG n hn)).symm
  rw [← hu₂, hu₁, hs]

private lemma hasFormalBilateralSum_congr {f g : ℤ → LaurentSeries ℚ} {S : LaurentSeries ℚ}
    (hfg : ∀ n : ℤ, f n = g n) (hf : HasFormalBilateralSum f S) :
    HasFormalBilateralSum g S := by
  intro k
  obtain ⟨F, hF, hs⟩ := hf k
  exact ⟨F, fun n hn => by rw [← hfg n]; exact hF n hn,
    by rw [← hs]; exact Finset.sum_congr rfl (fun n _ => by rw [hfg n])⟩

private lemma hasFormalBilateralSum_neg_index {f : ℤ → LaurentSeries ℚ} {S : LaurentSeries ℚ}
    (hf : HasFormalBilateralSum f S) : HasFormalBilateralSum (fun n => f (-n)) S := by
  intro k
  obtain ⟨F, hF, hs⟩ := hf k
  refine ⟨F.image Neg.neg, ?_, ?_⟩
  · intro n hn
    apply hF (-n)
    intro hmem
    apply hn
    rw [Finset.mem_image]
    exact ⟨-n, hmem, neg_neg n⟩
  · rw [Finset.sum_image (fun a _ b _ hab => neg_injective hab)]
    simpa [neg_neg] using hs

private lemma hasFormalBilateralSum_neg {f : ℤ → LaurentSeries ℚ} {S : LaurentSeries ℚ}
    (hf : HasFormalBilateralSum f S) : HasFormalBilateralSum (fun n => -f n) (-S) := by
  intro k
  obtain ⟨F, hF, hs⟩ := hf k
  refine ⟨F, fun n hn => by simp [hF n hn], ?_⟩
  simp [Finset.sum_neg_distrib, hs]

private lemma hasFormalBilateralSum_sub {f g : ℤ → LaurentSeries ℚ} {S T : LaurentSeries ℚ}
    (hf : HasFormalBilateralSum f S) (hg : HasFormalBilateralSum g T) :
    HasFormalBilateralSum (fun n => f n - g n) (S - T) := by
  intro k
  obtain ⟨F₁, hF₁, hs₁⟩ := hf k
  obtain ⟨F₂, hF₂, hs₂⟩ := hg k
  refine ⟨F₁ ∪ F₂, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_union, not_or] at hn
    simp [hF₁ n hn.1, hF₂ n hn.2]
  · have h₁ : (∑ n ∈ F₁ ∪ F₂, (f n).coeff k) = S.coeff k :=
      hasFormalBilateralSum_sum_eq hf k (F₁ ∪ F₂) (fun n hn =>
        hF₁ n (fun hm => hn (Finset.mem_union_left F₂ hm)))
    have h₂ : (∑ n ∈ F₁ ∪ F₂, (g n).coeff k) = T.coeff k :=
      hasFormalBilateralSum_sum_eq hg k (F₁ ∪ F₂) (fun n hn =>
        hF₂ n (fun hm => hn (Finset.mem_union_right F₁ hm)))
    simp [Finset.sum_sub_distrib, h₁, h₂]

private lemma hasFormalBilateralSum_mul_left (P : PowerSeries ℚ) {f : ℤ → LaurentSeries ℚ}
    {S : LaurentSeries ℚ} (hsupp : ∀ n : ℤ, ∀ k : ℤ, k < 0 → (f n).coeff k = 0)
    (hf : HasFormalBilateralSum f S) :
    HasFormalBilateralSum (fun n => (P : LaurentSeries ℚ) * f n) ((P : LaurentSeries ℚ) * S) := by
  have hSneg : ∀ k : ℤ, k < 0 → S.coeff k = 0 := by
    intro k hk
    rw [← hasFormalBilateralSum_sum_eq hf k ∅ (fun n _ => hsupp n k hk)]
    simp
  have hmul : ∀ X : LaurentSeries ℚ, (∀ j : ℤ, j < 0 → X.coeff j = 0) →
      ∀ d : ℕ, ((P : LaurentSeries ℚ) * X).coeff (d : ℤ) =
        ∑ i ∈ Finset.range (d + 1), PowerSeries.coeff i P * X.coeff ((d - i : ℕ) : ℤ) := by
    intro X hX d
    have hXps : ∃ Q : PowerSeries ℚ, (Q : LaurentSeries ℚ) = X := by
      refine ⟨PowerSeries.mk fun m => X.coeff (m : ℤ), ?_⟩
      ext j
      by_cases hj : 0 ≤ j
      · lift j to ℕ using hj
        rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
      · have hj' : j < 0 := lt_of_not_ge hj
        rw [hX j hj', HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨m, rfl⟩
        exact (Int.natCast_nonneg m).not_gt hj'
    obtain ⟨Q, rfl⟩ := hXps
    rw [← map_mul (HahnSeries.ofPowerSeries ℤ ℚ),
      show ((HahnSeries.ofPowerSeries ℤ ℚ) (P * Q)).coeff (d : ℤ) =
        PowerSeries.coeff d (P * Q) from LaurentSeries.coeff_coe_powerSeries (P * Q) d,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LaurentSeries.coeff_coe_powerSeries]
  intro k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    choose F hF hsum using fun i : ℕ => hf (i : ℤ)
    let G : Finset ℤ := (Finset.range (k + 1)).biUnion fun i => F (k - i)
    refine ⟨G, ?_, ?_⟩
    · intro n hn
      rw [hmul (f n) (hsupp n) k]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hn' : n ∉ F (k - i) := fun hm => hn (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)
      rw [hF (k - i) n hn', mul_zero]
    · calc
        (∑ n ∈ G, ((P : LaurentSeries ℚ) * f n).coeff (k : ℤ))
            = ∑ n ∈ G, ∑ i ∈ Finset.range (k + 1),
                PowerSeries.coeff i P * (f n).coeff ((k - i : ℕ) : ℤ) :=
              Finset.sum_congr rfl fun n _ => hmul (f n) (hsupp n) k
        _ = ∑ i ∈ Finset.range (k + 1),
              PowerSeries.coeff i P * ∑ n ∈ G, (f n).coeff ((k - i : ℕ) : ℤ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
        _ = ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i P * S.coeff ((k - i : ℕ) : ℤ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              congr 1
              exact hasFormalBilateralSum_sum_eq hf ((k - i : ℕ) : ℤ) G fun n hn =>
                hF (k - i) n fun hm => hn (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)
        _ = ((P : LaurentSeries ℚ) * S).coeff (k : ℤ) := (hmul S hSneg k).symm
  · have hk' : k < 0 := lt_of_not_ge hk
    have hmul_neg : ∀ X : LaurentSeries ℚ, (∀ j : ℤ, j < 0 → X.coeff j = 0) →
        ((P : LaurentSeries ℚ) * X).coeff k = 0 := by
      intro X hX
      have hXps : ∃ Q : PowerSeries ℚ, (Q : LaurentSeries ℚ) = X := by
        refine ⟨PowerSeries.mk fun m => X.coeff (m : ℤ), ?_⟩
        ext j
        by_cases hj : 0 ≤ j
        · lift j to ℕ using hj
          rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]
        · rw [hX j (lt_of_not_ge hj), HahnSeries.ofPowerSeries_apply,
            HahnSeries.embDomain_of_notMem_range]
          rintro ⟨m, rfl⟩
          exact (Int.natCast_nonneg m).not_gt (lt_of_not_ge hj)
      obtain ⟨Q, rfl⟩ := hXps
      rw [← map_mul (HahnSeries.ofPowerSeries ℤ ℚ), HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range]
      rintro ⟨m, rfl⟩
      exact (Int.natCast_nonneg m).not_gt hk'
    exact ⟨∅, fun n _ => hmul_neg (f n) (hsupp n), by simp [hmul_neg S hSneg]⟩

private lemma laurentX_zpow (n : ℤ) : laurentX ^ n = HahnSeries.single n (1 : ℚ) := by
  unfold laurentX
  cases n with
  | ofNat m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.single_pow]
      simp
  | negSucc m =>
      rw [zpow_negSucc]
      apply inv_eq_of_mul_eq_one_right
      rw [HahnSeries.single_pow, HahnSeries.single_mul_single]
      have hadd : ((m + 1 : ℕ) : ℤ) • (1 : ℤ) + Int.negSucc m = 0 := by
        simp only [smul_eq_mul, mul_one]; omega
      simp only [one_pow, mul_one]
      have hadd' : (m : ℤ) + 1 + Int.negSucc m = 0 := by omega
      rw [show (m + 1) • (1 : ℤ) + Int.negSucc m = (m : ℤ) + 1 + Int.negSucc m by
        simp, hadd']
      rfl

private lemma rat_zpow_mul_single (c : ℚ) (e s : ℤ) :
    (c : LaurentSeries ℚ) ^ e * HahnSeries.single s (1 : ℚ) = HahnSeries.single s (c ^ e) := by
  have hc : (c : LaurentSeries ℚ) ^ e = HahnSeries.single 0 (c ^ e) := by
    rw [show (c : LaurentSeries ℚ) = HahnSeries.C c by simp, ← map_zpow₀]
    rfl
  rw [hc, HahnSeries.single_mul_single, zero_add, mul_one]

private lemma ico_one_succ (n : ℕ) : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private lemma constantCoeff_map_int (P : PowerSeries ℤ) :
    PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) P) =
      ((PowerSeries.constantCoeff (R := ℤ) P : ℤ) : ℚ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, Int.coe_castRingHom]

private lemma coeff_two_mul_int (d : ℕ) (P : PowerSeries ℤ) :
    PowerSeries.coeff d (2 * P) = 2 * PowerSeries.coeff d P := by
  rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]

private lemma coeff_four_mul_int (d : ℕ) (P : PowerSeries ℤ) :
    PowerSeries.coeff d (4 * P) = 4 * PowerSeries.coeff d P := by
  rw [show (4 : PowerSeries ℤ) = PowerSeries.C 4 by simp, PowerSeries.coeff_C_mul]

private lemma coeff_two_mul_rat (d : ℕ) (P : PowerSeries ℚ) :
    PowerSeries.coeff d (2 * P) = 2 * PowerSeries.coeff d P := by
  rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul]

private lemma laurentX_pow (n : ℕ) :
    laurentX ^ n = ((PowerSeries.X ^ n : PowerSeries ℚ) : LaurentSeries ℚ) := by
  rw [← zpow_natCast, laurentX_zpow, HahnSeries.ofPowerSeries_X_pow]

private lemma coe_ps_coeff_neg (P : PowerSeries ℚ) {k : ℤ} (hk : k < 0) :
    (P : LaurentSeries ℚ).coeff k = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩
  exact (Int.natCast_nonneg m).not_gt hk

private lemma toLaurentQ_eq_iff (P Q : PowerSeries ℤ) :
    toLaurentQ P = toLaurentQ Q ↔ P = Q := by
  constructor
  · intro h
    ext d
    have hd := congr_arg (fun S : LaurentSeries ℚ => S.coeff (d : ℤ)) h
    simp only [toLaurentQ, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
      Int.coe_castRingHom] at hd
    exact Int.cast_injective hd
  · rintro rfl
    rfl

private lemma coeff_X_pow_mul_eq_zero {R : Type*} [Semiring R] (f : PowerSeries R) {m d : ℕ}
    (hd : d < m) : PowerSeries.coeff d (PowerSeries.X ^ m * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le_of_lt hd]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommSemiring R]
    {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) :
    ∀ {k d : ℕ}, d < k → PowerSeries.coeff d (f ^ k) = 0
  | 0, d, hd => absurd hd (Nat.not_lt_zero d)
  | 1, 0, _ => by simpa [pow_one] using hf
  | 1, d + 1, hd => by omega
  | k + 2, d, hd => by
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h2 : p.2 = 0
      · have hf0 : PowerSeries.coeff 0 f = 0 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hf
        rw [h2, hf0, mul_zero]
      · have h1 : p.1 < k + 1 := by omega
        rw [coeff_pow_eq_zero_of_constantCoeff_zero hf h1, zero_mul]

private lemma theta4_hasFormalBilateralSum :
    HasFormalBilateralSum theta4Term (toLaurentQ theta4Series) := by
  intro k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    refine ⟨Finset.Icc (-(k : ℤ)) (k : ℤ), ?_, ?_⟩
    · intro n hn
      have hne : (k : ℤ) ≠ n ^ 2 := by
        intro heq
        apply hn
        rw [Finset.mem_Icc]
        exact abs_le.mp (by nlinarith [abs_nonneg n, sq_abs n])
      unfold theta4Term
      rw [laurentX_zpow, rat_zpow_mul_single]
      exact HahnSeries.coeff_single_of_ne hne
    · simp only [toLaurentQ, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
        Int.coe_castRingHom, theta4Series, PowerSeries.coeff_mk]
      have hterm : ∀ n : ℤ, (theta4Term n).coeff (k : ℤ) =
          if n ^ 2 = (k : ℤ) then (-1 : ℚ) ^ n else 0 := by
        intro n
        unfold theta4Term
        rw [laurentX_zpow, rat_zpow_mul_single]
        by_cases h : n ^ 2 = (k : ℤ)
        · rw [if_pos h, ← h, HahnSeries.coeff_single_same]
        · rw [if_neg h, HahnSeries.coeff_single_of_ne (Ne.symm h)]
      simp_rw [hterm]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · rw [if_neg hk0, Int.cast_sum]
        have hsplit : Finset.Icc (-(k : ℤ)) (k : ℤ) =
            insert (0 : ℤ) ((Finset.Icc 1 k).image (fun m : ℕ => (m : ℤ)) ∪
              (Finset.Icc 1 k).image (fun m : ℕ => -(m : ℤ))) := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hn
            by_cases h0 : n = 0
            · exact Or.inl h0
            · refine Or.inr ?_
              by_cases hp : 0 < n
              · exact Or.inl ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩
              · exact Or.inr ⟨(-n).toNat, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
        have h0not : (0 : ℤ) ∉ (Finset.Icc 1 k).image (fun m : ℕ => (m : ℤ)) ∪
            (Finset.Icc 1 k).image (fun m : ℕ => -(m : ℤ)) := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists]
          exact ⟨fun m hm => by omega, fun m hm => by omega⟩
        have hdisj : Disjoint ((Finset.Icc 1 k).image (fun m : ℕ => (m : ℤ)))
            ((Finset.Icc 1 k).image (fun m : ℕ => -(m : ℤ))) := by
          rw [Finset.disjoint_left]
          simp only [Finset.mem_image, Finset.mem_Icc]
          rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
          omega
        rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
          Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_injective h))]
        have h0z : (if (0 : ℤ) ^ 2 = (k : ℤ) then (-1 : ℚ) ^ (0 : ℤ) else 0) = 0 :=
          if_neg (by omega)
        rw [h0z, zero_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hnegpow : (-1 : ℚ) ^ (-(m : ℤ)) = (-1 : ℚ) ^ m := by
          rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
          rcases Nat.even_or_odd m with hm | hm
          · simp [hm.neg_one_pow]
          · simp [hm.neg_one_pow]
        have hsq : ((m : ℤ) ^ 2 = (k : ℤ)) ↔ m ^ 2 = k := by exact_mod_cast Iff.rfl
        simp only [neg_sq, zpow_natCast, hnegpow, hsq]
        by_cases hmk : m ^ 2 = k
        · simp [hmk, two_mul]
        · simp [hmk]
  · have hk' : k < 0 := lt_of_not_ge hk
    refine ⟨∅, ?_, ?_⟩
    · intro n _
      unfold theta4Term
      rw [laurentX_zpow, rat_zpow_mul_single]
      exact HahnSeries.coeff_single_of_ne (by linarith [sq_nonneg n])
    · simp [toLaurentQ, coe_ps_coeff_neg _ hk']

private lemma theta3_hasFormalBilateralSum :
    HasFormalBilateralSum theta3Term (toLaurentQ theta3Series) := by
  intro k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    refine ⟨Finset.Icc (-(k : ℤ)) (k : ℤ), ?_, ?_⟩
    · intro n hn
      unfold theta3Term
      rw [laurentX_zpow]
      refine HahnSeries.coeff_single_of_ne fun heq => hn ?_
      rw [Finset.mem_Icc]
      exact abs_le.mp (by nlinarith [abs_nonneg n, sq_abs n])
    · simp only [toLaurentQ, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
        Int.coe_castRingHom, theta3Series, PowerSeries.coeff_mk]
      have hterm : ∀ n : ℤ, (theta3Term n).coeff (k : ℤ) =
          if n ^ 2 = (k : ℤ) then (1 : ℚ) else 0 := by
        intro n
        unfold theta3Term
        rw [laurentX_zpow]
        by_cases h : n ^ 2 = (k : ℤ)
        · rw [if_pos h, ← h, HahnSeries.coeff_single_same]
        · rw [if_neg h, HahnSeries.coeff_single_of_ne (Ne.symm h)]
      simp_rw [hterm]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · rw [if_neg hk0, Int.cast_sum]
        have hsplit : Finset.Icc (-(k : ℤ)) (k : ℤ) =
            insert (0 : ℤ) ((Finset.Icc 1 k).image (fun m : ℕ => (m : ℤ)) ∪
              (Finset.Icc 1 k).image (fun m : ℕ => -(m : ℤ))) := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hn
            by_cases h0 : n = 0
            · exact Or.inl h0
            · refine Or.inr ?_
              by_cases hp : 0 < n
              · exact Or.inl ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩
              · exact Or.inr ⟨(-n).toNat, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
        have h0not : (0 : ℤ) ∉ (Finset.Icc 1 k).image (fun m : ℕ => (m : ℤ)) ∪
            (Finset.Icc 1 k).image (fun m : ℕ => -(m : ℤ)) := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists]
          exact ⟨fun m hm => by omega, fun m hm => by omega⟩
        have hdisj : Disjoint ((Finset.Icc 1 k).image (fun m : ℕ => (m : ℤ)))
            ((Finset.Icc 1 k).image (fun m : ℕ => -(m : ℤ))) := by
          rw [Finset.disjoint_left]
          simp only [Finset.mem_image, Finset.mem_Icc]
          rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
          omega
        rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
          Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_injective h))]
        rw [if_neg (by omega : (0 : ℤ) ^ 2 ≠ (k : ℤ)), zero_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsq : ((m : ℤ) ^ 2 = (k : ℤ)) ↔ m ^ 2 = k := by exact_mod_cast Iff.rfl
        simp only [neg_sq, hsq]
        by_cases hmk : m ^ 2 = k <;> simp [hmk, one_add_one_eq_two]
  · have hk' : k < 0 := lt_of_not_ge hk
    refine ⟨∅, ?_, by simp [toLaurentQ, coe_ps_coeff_neg _ hk']⟩
    intro n _
    unfold theta3Term
    rw [laurentX_zpow]
    exact HahnSeries.coeff_single_of_ne (by linarith [sq_nonneg n])

private lemma satisfiesTheta4Eq_iff (A : PowerSeries ℤ) :
    SatisfiesTheta4Eq A ↔ SatisfiesBilateralEq theta4Series A := by
  constructor
  · rintro ⟨S, hS, hA⟩
    rw [hasFormalBilateralSum_unique hS theta4_hasFormalBilateralSum] at hA
    exact hA
  · intro hA
    exact ⟨toLaurentQ theta4Series, theta4_hasFormalBilateralSum, hA⟩

private lemma satisfiesTheta3Eq_iff (A : PowerSeries ℤ) :
    SatisfiesTheta3Eq A ↔ SatisfiesBilateralEq theta3Series A := by
  constructor
  · rintro ⟨S, hS, hA⟩
    rw [hasFormalBilateralSum_unique hS theta3_hasFormalBilateralSum] at hA
    exact hA
  · intro hA
    exact ⟨toLaurentQ theta3Series, theta3_hasFormalBilateralSum, hA⟩

private lemma coe_ps_inv (P : PowerSeries ℚ) (hP : PowerSeries.constantCoeff P ≠ 0) :
    ((P : LaurentSeries ℚ))⁻¹ = ((P⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) := by
  have hmul : (P : LaurentSeries ℚ) * (P⁻¹ : PowerSeries ℚ) = 1 := by
    rw [← map_mul (HahnSeries.ofPowerSeries ℤ ℚ), PowerSeries.mul_inv_cancel P hP, map_one]
  exact inv_eq_of_mul_eq_one_right hmul

private lemma neg_branch_rewrite (B : PowerSeries ℚ) (m : ℕ) (hm : 1 ≤ m) (e : ℕ) (he : 1 ≤ e) :
    laurentX ^ (-(m : ℤ)) * ((B : LaurentSeries ℚ) - laurentX ^ (-(m : ℤ))) ^ (-(e : ℤ)) =
      (((-1 : PowerSeries ℚ) ^ e * PowerSeries.X ^ (m * e - m) *
        ((1 - PowerSeries.X ^ m * B)⁻¹) ^ e : PowerSeries ℚ) : LaurentSeries ℚ) := by
  have h1c : PowerSeries.constantCoeff (1 - PowerSeries.X ^ m * B) ≠ 0 := by
    have hm0 : m ≠ 0 := by omega
    simp [map_pow, PowerSeries.constantCoeff_X, hm0]
  have hfac : (B : LaurentSeries ℚ) - laurentX ^ (-(m : ℤ)) =
      -laurentX ^ (-(m : ℤ)) *
        ((1 - PowerSeries.X ^ m * B : PowerSeries ℚ) : LaurentSeries ℚ) := by
    have hxm : laurentX ^ (-(m : ℤ)) * laurentX ^ (m : ℤ) = 1 := by
      rw [← zpow_add₀ (by simp [laurentX]), neg_add_cancel, zpow_zero]
    have hcast : ((1 - PowerSeries.X ^ m * B : PowerSeries ℚ) : LaurentSeries ℚ) =
        1 - laurentX ^ (m : ℤ) * (B : LaurentSeries ℚ) := by
      rw [map_sub, map_one, map_mul, zpow_natCast, laurentX_pow]
    rw [hcast]
    calc
      (B : LaurentSeries ℚ) - laurentX ^ (-(m : ℤ))
          = (laurentX ^ (-(m : ℤ)) * laurentX ^ (m : ℤ)) * (B : LaurentSeries ℚ) -
              laurentX ^ (-(m : ℤ)) := by rw [hxm, one_mul]
      _ = -laurentX ^ (-(m : ℤ)) * (1 - laurentX ^ (m : ℤ) * (B : LaurentSeries ℚ)) := by ring
  have hlx : laurentX ≠ 0 := by simp [laurentX]
  conv_lhs =>
    arg 2
    rw [zpow_neg, zpow_natCast, hfac, mul_pow, mul_inv_rev,
      mul_comm _ (((-laurentX ^ (-(m : ℤ))) ^ e)⁻¹), ← inv_pow (HahnSeries.ofPowerSeries ℤ ℚ _),
      coe_ps_inv _ h1c]
  have hneg :
      ((-laurentX ^ (-(m : ℤ))) ^ e)⁻¹ = (-1 : ℚ) ^ e * laurentX ^ ((m * e : ℕ) : ℤ) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_inv_rev, mul_comm]
    have h1 : (((-1 : ℚ) ^ e : LaurentSeries ℚ))⁻¹ = (-1 : ℚ) ^ e := by
      rcases Nat.even_or_odd e with hpar | hpar <;> simp [hpar.neg_one_pow]
    have h2 : ((laurentX ^ (-(m : ℤ))) ^ e)⁻¹ = laurentX ^ ((m * e : ℕ) : ℤ) := by
      rw [← zpow_natCast (laurentX ^ _), ← zpow_mul, ← zpow_neg]
      congr 1
      push_cast
      ring
    have h1' : ((-1 : LaurentSeries ℚ) ^ e)⁻¹ = ((-1 : ℚ) ^ e : LaurentSeries ℚ) := by
      rcases Nat.even_or_odd e with hpar | hpar <;> simp [hpar.neg_one_pow]
    rw [h1', h2]
  rw [hneg]
  have hme : m ≤ m * e := Nat.le_mul_of_pos_right m he
  have hexp : laurentX ^ (-(m : ℤ)) * ((-1 : ℚ) ^ e * laurentX ^ ((m * e : ℕ) : ℤ)) =
      (-1 : ℚ) ^ e * laurentX ^ (m * e - m) := by
    calc
      laurentX ^ (-(m : ℤ)) * ((-1 : ℚ) ^ e * laurentX ^ ((m * e : ℕ) : ℤ))
          = (-1 : ℚ) ^ e * (laurentX ^ (-(m : ℤ)) * laurentX ^ ((m * e : ℕ) : ℤ)) := by ring
      _ = (-1 : ℚ) ^ e * laurentX ^ (-(m : ℤ) + ((m * e : ℕ) : ℤ)) := by
          rw [← zpow_add₀ hlx]
      _ = (-1 : ℚ) ^ e * laurentX ^ (((m * e - m : ℕ) : ℤ)) := by
          congr 2
          omega
      _ = (-1 : ℚ) ^ e * laurentX ^ (m * e - m) := by rw [zpow_natCast]
  rw [← mul_assoc, hexp, laurentX_pow]
  have hc1 : ((-1 : ℚ) ^ e : LaurentSeries ℚ) =
      (((-1 : PowerSeries ℚ) ^ e : PowerSeries ℚ) : LaurentSeries ℚ) := by
    rcases Nat.even_or_odd e with hpar | hpar <;> simp [hpar.neg_one_pow]
  rw [hc1, ← map_mul (HahnSeries.ofPowerSeries ℤ ℚ), ← map_pow (HahnSeries.ofPowerSeries ℤ ℚ),
    ← map_mul (HahnSeries.ofPowerSeries ℤ ℚ)]

private lemma bilateral_summand_general_ps (B : PowerSeries ℚ)
    (hB : PowerSeries.constantCoeff B ≠ 1)
    (n : ℤ) :
    laurentX ^ n * ((B : LaurentSeries ℚ) - laurentX ^ n) ^ (n - 1) =
      (((match n with
        | Int.ofNat 0 => (B - 1)⁻¹
        | Int.ofNat (k + 1) => PowerSeries.X ^ (k + 1) * (B - PowerSeries.X ^ (k + 1)) ^ k
        | Int.negSucc k =>
            (-1 : PowerSeries ℚ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
              ((1 - PowerSeries.X ^ (k + 1) * B)⁻¹) ^ (k + 2)) : PowerSeries ℚ) :
        LaurentSeries ℚ) := by
  cases n with
  | ofNat m =>
      cases m with
      | zero =>
          have hB1 : PowerSeries.constantCoeff (B - 1) ≠ 0 := by
            rw [map_sub, map_one]
            exact sub_ne_zero.mpr hB
          simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, one_mul, zero_sub,
            zpow_neg_one]
          rw [show (B : LaurentSeries ℚ) - 1 = ((B - 1 : PowerSeries ℚ) : LaurentSeries ℚ) by
            rw [map_sub, map_one], coe_ps_inv _ hB1]
      | succ k =>
          have h1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
          rw [Int.ofNat_eq_natCast, h1, zpow_natCast, zpow_natCast, laurentX_pow]
          rw [← map_sub (HahnSeries.ofPowerSeries ℤ ℚ), ← map_pow (HahnSeries.ofPowerSeries ℤ ℚ),
            ← map_mul (HahnSeries.ofPowerSeries ℤ ℚ)]
  | negSucc k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have heq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
      have hexp : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by omega
      have hsub : (k + 1) * (k + 2) - (k + 1) = (k + 1) ^ 2 := by
        have : (k + 1) * (k + 2) = (k + 1) ^ 2 + (k + 1) := by ring
        omega
      dsimp only
      rw [heq, hexp]
      have h := neg_branch_rewrite B (k + 1) hk1 (k + 2) (by omega)
      simpa [hsub] using h

private lemma inv_map_int_of_one (P : PowerSeries ℤ) (hP : PowerSeries.constantCoeff P = 1) :
    (PowerSeries.map (Int.castRingHom ℚ) P)⁻¹ =
      PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.invOfUnit P 1) := by
  have hQ : PowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) P) ≠ 0 := by
    rw [constantCoeff_map_int, hP]; norm_num
  rw [PowerSeries.inv_eq_iff_mul_eq_one hQ, ← map_mul,
    PowerSeries.invOfUnit_mul P 1 (by simpa using hP), map_one]

private noncomputable def intBilateralTerm (A : PowerSeries ℤ) (n : ℤ) : PowerSeries ℤ :=
  match n with
  | Int.ofNat 0 => PowerSeries.invOfUnit (2 * A - 1) 1
  | Int.ofNat (k + 1) => PowerSeries.X ^ (k + 1) * (2 * A - PowerSeries.X ^ (k + 1)) ^ k
  | Int.negSucc k =>
      (-1 : PowerSeries ℤ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
        PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ (k + 1) * A) 1 ^ (k + 2)

private noncomputable def intBilateralSeries (A : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), PowerSeries.coeff d (intBilateralTerm A n)

private lemma intBilateralTerm_coeff_zero (A : PowerSeries ℤ) {d : ℕ} {n : ℤ}
    (hn : n ∉ Finset.Icc (-(d : ℤ)) (d : ℤ)) :
    PowerSeries.coeff d (intBilateralTerm A n) = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hn
  cases n with
  | ofNat m =>
      cases m with
      | zero =>
          exfalso
          rcases hn with h | h <;> simp only [Int.ofNat_eq_natCast, Nat.cast_zero] at h <;> omega
      | succ k =>
          simp only [Int.ofNat_eq_natCast] at hn
          have hlt : d < k + 1 := by omega
          simpa [intBilateralTerm] using
            coeff_X_pow_mul_eq_zero ((2 * A - PowerSeries.X ^ (k + 1)) ^ k) hlt
  | negSucc k =>
      have hlt : d < k + 1 := by omega
      have hsq : d < (k + 1) ^ 2 := by nlinarith
      dsimp only [intBilateralTerm]
      rw [show (-1 : PowerSeries ℤ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
            PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ (k + 1) * A) 1 ^ (k + 2) =
          PowerSeries.X ^ ((k + 1) ^ 2) * ((-1 : PowerSeries ℤ) ^ (k + 2) *
            PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ (k + 1) * A) 1 ^ (k + 2)) by ring]
      exact coeff_X_pow_mul_eq_zero _ hsq

private lemma bilateralSummand_eq_toLaurentQ (A : PowerSeries ℤ)
    (hA : PowerSeries.constantCoeff A = 1) (n : ℤ) :
    bilateralSummand A n = toLaurentQ (intBilateralTerm A n) := by
  let B : PowerSeries ℚ := 2 * PowerSeries.map (Int.castRingHom ℚ) A
  have hB : PowerSeries.constantCoeff B ≠ 1 := by simp [B, map_ofNat, constantCoeff_map_int, hA]
  have h2A : 2 * toLaurentQ A = (B : LaurentSeries ℚ) := by
    simp only [toLaurentQ, B, map_mul, map_ofNat]
  unfold bilateralSummand
  rw [h2A]
  cases n with
  | ofNat m =>
      cases m with
      | zero =>
          have h := bilateral_summand_general_ps B hB (Int.ofNat 0)
          rw [h]
          have h21 : PowerSeries.constantCoeff (2 * A - 1) = 1 := by
            simp [map_sub, map_mul, map_ofNat, hA]
          have hmap : B - 1 = PowerSeries.map (Int.castRingHom ℚ) (2 * A - 1) := by
            simp [B, map_sub, map_mul, map_ofNat]
          rw [hmap, inv_map_int_of_one _ h21]
          rfl
      | succ k =>
          have h := bilateral_summand_general_ps B hB (Int.ofNat (k + 1))
          rw [h]
          simp [toLaurentQ, intBilateralTerm, B, map_mul, map_sub, map_pow, map_ofNat]
  | negSucc k =>
      have h := bilateral_summand_general_ps B hB (Int.negSucc k)
      rw [h]
      have h1c : PowerSeries.constantCoeff (1 - 2 * PowerSeries.X ^ (k + 1) * A) = 1 := by
        simp [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X]
      have hmap : 1 - PowerSeries.X ^ (k + 1) * B =
          PowerSeries.map (Int.castRingHom ℚ) (1 - 2 * PowerSeries.X ^ (k + 1) * A) := by
        simp only [B, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X, map_ofNat]
        ring
      dsimp only at h ⊢
      rw [hmap, inv_map_int_of_one _ h1c]
      simp [toLaurentQ, intBilateralTerm, map_mul, map_pow]

private lemma intBilateralSeries_hasSum (A : PowerSeries ℤ)
    (hA : PowerSeries.constantCoeff A = 1) :
    HasFormalBilateralSum (bilateralSummand A) (toLaurentQ (intBilateralSeries A)) := by
  intro k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    refine ⟨Finset.Icc (-(k : ℤ)) (k : ℤ), ?_, ?_⟩
    · intro n hn
      rw [bilateralSummand_eq_toLaurentQ A hA n]
      simp [toLaurentQ, LaurentSeries.coeff_coe_powerSeries, intBilateralTerm_coeff_zero A hn]
    · simp [bilateralSummand_eq_toLaurentQ A hA, toLaurentQ, LaurentSeries.coeff_coe_powerSeries,
        intBilateralSeries]
  · have hk' : k < 0 := lt_of_not_ge hk
    refine ⟨∅, fun n _ => ?_, by simp [toLaurentQ, coe_ps_coeff_neg _ hk']⟩
    rw [bilateralSummand_eq_toLaurentQ A hA n]
    exact coe_ps_coeff_neg _ hk'

private lemma bilateral_general_hasSum (B : PowerSeries ℚ)
    (hB : PowerSeries.constantCoeff B ≠ 1) :
    ∃ S : PowerSeries ℚ,
      HasFormalBilateralSum
        (fun n : ℤ => laurentX ^ n * ((B : LaurentSeries ℚ) - laurentX ^ n) ^ (n - 1))
        (S : LaurentSeries ℚ) ∧
      PowerSeries.constantCoeff S = (PowerSeries.constantCoeff B - 1)⁻¹ := by
  let t : ℤ → PowerSeries ℚ := fun n =>
    match n with
    | Int.ofNat 0 => (B - 1)⁻¹
    | Int.ofNat (k + 1) => PowerSeries.X ^ (k + 1) * (B - PowerSeries.X ^ (k + 1)) ^ k
    | Int.negSucc k =>
        (-1 : PowerSeries ℚ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
          ((1 - PowerSeries.X ^ (k + 1) * B)⁻¹) ^ (k + 2)
  have ht0 : ∀ (d : ℕ) (n : ℤ), n ∉ Finset.Icc (-(d : ℤ)) (d : ℤ) →
      PowerSeries.coeff d (t n) = 0 := by
    intro d n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    cases n with
    | ofNat m =>
        cases m with
        | zero =>
            exfalso
            rcases hn with h | h <;> simp only [Int.ofNat_eq_natCast, Nat.cast_zero] at h <;> omega
        | succ k =>
            simp only [Int.ofNat_eq_natCast] at hn
            exact coeff_X_pow_mul_eq_zero _ (by omega)
    | negSucc k =>
        have hsq : d < (k + 1) ^ 2 := by
          have : d < k + 1 := by omega
          nlinarith
        dsimp only [t]
        rw [show (-1 : PowerSeries ℚ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
              ((1 - PowerSeries.X ^ (k + 1) * B)⁻¹) ^ (k + 2) =
            PowerSeries.X ^ ((k + 1) ^ 2) * ((-1 : PowerSeries ℚ) ^ (k + 2) *
              ((1 - PowerSeries.X ^ (k + 1) * B)⁻¹) ^ (k + 2)) by ring]
        exact coeff_X_pow_mul_eq_zero _ hsq
  let S : PowerSeries ℚ := PowerSeries.mk fun d =>
    ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), PowerSeries.coeff d (t n)
  refine ⟨S, ?_, ?_⟩
  · intro k
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      refine ⟨Finset.Icc (-(k : ℤ)) (k : ℤ), ?_, ?_⟩
      · intro n hn
        dsimp only
        rw [bilateral_summand_general_ps B hB n, LaurentSeries.coeff_coe_powerSeries]
        exact ht0 k n hn
      · dsimp only
        simp_rw [bilateral_summand_general_ps B hB, LaurentSeries.coeff_coe_powerSeries]
        rw [PowerSeries.coeff_mk]
    · have hk' : k < 0 := lt_of_not_ge hk
      refine ⟨∅, fun n _ => ?_, by simp [coe_ps_coeff_neg S hk']⟩
      dsimp only
      rw [bilateral_summand_general_ps B hB n]
      exact coe_ps_coeff_neg _ hk'
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [S, t, PowerSeries.constantCoeff_inv, map_sub]

private lemma constantCoeff_eq_one_of_satisfies {F A : PowerSeries ℤ}
    (hF : PowerSeries.constantCoeff F = 1) (h : SatisfiesBilateralEq F A) :
    PowerSeries.constantCoeff A = 1 := by
  let B : PowerSeries ℚ := 2 * PowerSeries.map (Int.castRingHom ℚ) A
  have hB : PowerSeries.constantCoeff B ≠ 1 := by
    intro heq
    have hq : (2 : ℚ) * ((PowerSeries.constantCoeff (R := ℤ) A : ℤ) : ℚ) = 1 := by
      simpa [B, map_ofNat, constantCoeff_map_int] using heq
    have hz : 2 * PowerSeries.constantCoeff A = 1 := by exact_mod_cast hq
    omega
  obtain ⟨S, hS, hS0⟩ := bilateral_general_hasSum B hB
  have hS' : HasFormalBilateralSum (bilateralSummand A) (S : LaurentSeries ℚ) := by
    refine hasFormalBilateralSum_congr ?_ hS
    intro n
    simp [bilateralSummand, toLaurentQ, B, map_mul, map_ofNat]
  have heq := hasFormalBilateralSum_unique hS' h
  have hc0 := congr_arg (fun L : LaurentSeries ℚ => L.coeff 0) heq
  simp only [toLaurentQ, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_map_int, hF, Int.cast_one] at hc0
  rw [hS0] at hc0
  have hsub : PowerSeries.constantCoeff B - 1 = 1 := inv_eq_one.mp hc0
  have hq : (2 : ℚ) * ((PowerSeries.constantCoeff (R := ℤ) A : ℤ) : ℚ) - 1 = 1 := by
    simpa [B, map_ofNat, constantCoeff_map_int] using hsub
  have hz : 2 * PowerSeries.constantCoeff A - 1 = 1 := by exact_mod_cast hq
  omega

private lemma satisfiesBilateralEq_iff_eq {F A : PowerSeries ℤ}
    (hF : PowerSeries.constantCoeff F = 1) :
    SatisfiesBilateralEq F A ↔
      PowerSeries.constantCoeff A = 1 ∧ intBilateralSeries A = F := by
  constructor
  · intro h
    have hA := constantCoeff_eq_one_of_satisfies hF h
    have heq := hasFormalBilateralSum_unique (intBilateralSeries_hasSum A hA) h
    exact ⟨hA, (toLaurentQ_eq_iff _ _).mp heq⟩
  · rintro ⟨hA, rfl⟩
    exact intBilateralSeries_hasSum A hA

/-! ## Section 2: Universal bilateral vanishing and companion identities (2)–(6) -/

private lemma geom_inv_pow_coeff (U : PowerSeries ℚ) (hU : PowerSeries.constantCoeff U = 0)
    (m d : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff d (((1 - U)⁻¹) ^ m) =
      ∑ j ∈ Finset.range (d + 1),
        (Nat.choose (m + j - 1) j : ℚ) * PowerSeries.coeff d (U ^ j) := by
  have h1U : PowerSeries.constantCoeff (1 - U) ≠ 0 := by simp [hU]
  have hgeom : ∀ d' : ℕ, PowerSeries.coeff d' ((1 - U)⁻¹) =
      ∑ j ∈ Finset.range (d' + 1), PowerSeries.coeff d' (U ^ j) := by
    intro d'
    let G : PowerSeries ℚ := PowerSeries.mk fun r =>
      ∑ j ∈ Finset.range (r + 1), PowerSeries.coeff r (U ^ j)
    suffices hG : (1 - U) * G = 1 by
      have : (1 - U)⁻¹ = G := (PowerSeries.inv_eq_iff_mul_eq_one h1U).mpr (by rwa [mul_comm])
      simp [this, G]
    ext r
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hUG : (∑ i ∈ Finset.range (r + 1), PowerSeries.coeff i U * PowerSeries.coeff (r - i) G) =
        ∑ j ∈ Finset.range r, PowerSeries.coeff r (U ^ (j + 1)) := by
      have hext : ∀ i ∈ Finset.range (r + 1),
          PowerSeries.coeff i U * PowerSeries.coeff (r - i) G =
            ∑ j ∈ Finset.range r, PowerSeries.coeff i U * PowerSeries.coeff (r - i) (U ^ j) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have hU0 : PowerSeries.coeff 0 U = 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hU
          simp [hU0]
        · rw [PowerSeries.coeff_mk, Finset.mul_sum]
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
          intro j _ hj
          simp only [Finset.mem_range, not_lt] at hj
          rw [coeff_pow_eq_zero_of_constantCoeff_zero hU (by simp at hi ⊢; omega), mul_zero]
      rw [Finset.sum_congr rfl hext, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [hUG, Finset.sum_range_succ']
    simp [PowerSeries.coeff_one]
  induction m generalizing d with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          simpa using hgeom d
      | succ r =>
          have hr1 : 1 ≤ r + 1 := Nat.succ_pos r
          rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hstep : ∀ a ∈ Finset.range (d + 1),
              PowerSeries.coeff a (((1 - U)⁻¹) ^ (r + 1)) * PowerSeries.coeff (d - a) ((1 - U)⁻¹) =
                ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1),
                  (Nat.choose (r + j₁) j₁ : ℚ) *
                    (PowerSeries.coeff a (U ^ j₁) * PowerSeries.coeff (d - a) (U ^ j₂)) := by
            intro a ha
            rw [ih a hr1, hgeom (d - a)]
            have he1 : (∑ j ∈ Finset.range (a + 1),
                (Nat.choose (r + 1 + j - 1) j : ℚ) * PowerSeries.coeff a (U ^ j)) =
                ∑ j ∈ Finset.range (d + 1),
                  (Nat.choose (r + j) j : ℚ) * PowerSeries.coeff a (U ^ j) := by
              have hsub : Finset.range (a + 1) ⊆ Finset.range (d + 1) :=
                Finset.range_mono (by simp at ha; omega)
              rw [Finset.sum_subset hsub]
              · refine Finset.sum_congr rfl fun j _ => by
                  rw [show r + 1 + j - 1 = r + j by omega]
              · intro j _ hj
                simp only [Finset.mem_range, not_lt] at hj
                rw [coeff_pow_eq_zero_of_constantCoeff_zero hU hj, mul_zero]
            have he2 : (∑ j ∈ Finset.range (d - a + 1), PowerSeries.coeff (d - a) (U ^ j)) =
                ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff (d - a) (U ^ j) := by
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
              simp only [Finset.mem_range, not_lt] at hj
              exact coeff_pow_eq_zero_of_constantCoeff_zero hU hj
            rw [he1, he2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
          rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
          trans ∑ j₁ ∈ Finset.range (d + 1), ∑ j₂ ∈ Finset.range (d + 1),
              (Nat.choose (r + j₁) j₁ : ℚ) * PowerSeries.coeff d (U ^ (j₁ + j₂))
          · refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ => ?_
            rw [← Finset.mul_sum, pow_add, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          · trans ∑ j ∈ Finset.range (d + 1),
                (∑ j₁ ∈ Finset.range (j + 1), (Nat.choose (r + j₁) j₁ : ℚ)) *
                  PowerSeries.coeff d (U ^ j)
            · have htrunc : ∀ j₁ ∈ Finset.range (d + 1),
                  (∑ j₂ ∈ Finset.range (d + 1),
                    (Nat.choose (r + j₁) j₁ : ℚ) * PowerSeries.coeff d (U ^ (j₁ + j₂))) =
                  ∑ j ∈ Finset.Ico j₁ (d + 1),
                    (Nat.choose (r + j₁) j₁ : ℚ) * PowerSeries.coeff d (U ^ j) := by
                intro j₁ hj₁
                have hsplit : (∑ j₂ ∈ Finset.range (d + 1),
                    (Nat.choose (r + j₁) j₁ : ℚ) * PowerSeries.coeff d (U ^ (j₁ + j₂))) =
                    ∑ j₂ ∈ Finset.range (d + 1 - j₁),
                      (Nat.choose (r + j₁) j₁ : ℚ) * PowerSeries.coeff d (U ^ (j₁ + j₂)) := by
                  refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
                  intro j₂ _ hj₂
                  simp only [Finset.mem_range, not_lt] at hj₂
                  rw [coeff_pow_eq_zero_of_constantCoeff_zero hU (by omega), mul_zero]
                rw [hsplit]
                refine Finset.sum_bij (fun j₂ _ => j₁ + j₂) ?_ ?_ ?_ ?_
                · intro j₂ hj₂
                  simp at hj₁ hj₂ ⊢
                  omega
                · intro a _ b _ hab
                  omega
                · intro j hj
                  simp at hj
                  exact ⟨j - j₁, by simp; omega, by omega⟩
                · intro _ _
                  rfl
              rw [Finset.sum_congr rfl htrunc]
              simp_rw [Finset.sum_mul]
              symm
              calc
                (∑ j ∈ Finset.range (d + 1), ∑ j₁ ∈ Finset.range (j + 1),
                    (Nat.choose (r + j₁) j₁ : ℚ) * PowerSeries.coeff d (U ^ j))
                    = ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
                        (fun p => p.2 ≤ p.1),
                        (Nat.choose (r + p.2) p.2 : ℚ) * PowerSeries.coeff d (U ^ p.1) := by
                      rw [Finset.sum_filter, Finset.sum_product]
                      refine Finset.sum_congr rfl fun j hj => ?_
                      rw [← Finset.sum_filter]
                      congr 1
                      ext j₁
                      simp at hj ⊢
                      omega
                _ = ∑ j₁ ∈ Finset.range (d + 1), ∑ j ∈ Finset.Ico j₁ (d + 1),
                      (Nat.choose (r + j₁) j₁ : ℚ) * PowerSeries.coeff d (U ^ j) := by
                      rw [Finset.sum_filter, Finset.sum_product_right]
                      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
                      rw [← Finset.sum_filter]
                      congr 1
                      ext j
                      simp at hj₁ ⊢
                      omega
            · refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              have hhockey : ∀ t : ℕ,
                  (∑ j₁ ∈ Finset.range (t + 1), Nat.choose (r + j₁) j₁) =
                    Nat.choose (r + 1 + t) t := by
                intro t
                induction t with
                | zero => simp
                | succ s ihs =>
                    rw [Finset.sum_range_succ, ihs,
                      show r + 1 + (s + 1) = (r + 1 + s) + 1 by omega, Nat.choose_succ_succ',
                      show r + 1 + s = r + (s + 1) by omega, add_comm]
              rw [show r + 1 + 1 + j - 1 = r + 1 + j by omega, ← hhockey j, Nat.cast_sum]

/-- Universal formal bilateral vanishing identity of Paul D. Hanna (OEIS A363574): for every formal
power series `B ∈ ℚ[[x]]`, `∑_{n ∈ ℤ} x^n * (B(x) - x^n)^n = 0` holds formally in
`LaurentSeries ℚ`. -/
theorem bilateral_vanishing_identity (B : PowerSeries ℚ) :
    HasFormalBilateralSum
      (fun n : ℤ => laurentX ^ n * ((B : LaurentSeries ℚ) - laurentX ^ n) ^ n) 0 := by
  let f : ℤ → LaurentSeries ℚ :=
    fun n => laurentX ^ n * ((B : LaurentSeries ℚ) - laurentX ^ n) ^ n
  have hpos : ∀ n : ℕ, f (n : ℤ) =
      ((PowerSeries.X ^ n * (B - PowerSeries.X ^ n) ^ n : PowerSeries ℚ) : LaurentSeries ℚ) := by
    intro n
    simp only [f, zpow_natCast, laurentX_pow]
    rw [← map_sub (HahnSeries.ofPowerSeries ℤ ℚ), ← map_pow (HahnSeries.ofPowerSeries ℤ ℚ),
      ← map_mul (HahnSeries.ofPowerSeries ℤ ℚ)]
  have hneg : ∀ m : ℕ, 1 ≤ m → f (-(m : ℤ)) =
      (((-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * m - m) *
        ((1 - PowerSeries.X ^ m * B)⁻¹) ^ m : PowerSeries ℚ) : LaurentSeries ℚ) := by
    intro m hm
    exact neg_branch_rewrite B m hm m hm
  intro k
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    let F : Finset ℤ := Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k : ℤ)
    refine ⟨F, ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_Icc, not_and_or] at hn
      cases n with
      | ofNat m =>
          simp only [Int.ofNat_eq_natCast] at hn
          change (f (m : ℤ)).coeff (k : ℤ) = 0
          rw [hpos m, LaurentSeries.coeff_coe_powerSeries]
          exact coeff_X_pow_mul_eq_zero _ (by omega)
      | negSucc r =>
          have hm1 : 1 ≤ r + 1 := Nat.succ_pos r
          have hrk : k + 1 < r + 1 := by omega
          have hsub : k < (r + 1) * (r + 1) - (r + 1) := by
            have h1 : k + 1 ≤ r := by omega
            have h2 : (r + 1) * (r + 1) = (r + 1) * r + (r + 1) := by ring
            have h3 : k < (r + 1) * r := by nlinarith
            omega
          change (f (Int.negSucc r)).coeff (k : ℤ) = 0
          rw [show (Int.negSucc r : ℤ) = -((r + 1 : ℕ) : ℤ) by omega, hneg (r + 1) hm1,
            LaurentSeries.coeff_coe_powerSeries,
            show (-1 : PowerSeries ℚ) ^ (r + 1) * PowerSeries.X ^ ((r + 1) * (r + 1) - (r + 1)) *
                ((1 - PowerSeries.X ^ (r + 1) * B)⁻¹) ^ (r + 1) =
              PowerSeries.X ^ ((r + 1) * (r + 1) - (r + 1)) * ((-1 : PowerSeries ℚ) ^ (r + 1) *
                ((1 - PowerSeries.X ^ (r + 1) * B)⁻¹) ^ (r + 1)) by ring]
          exact coeff_X_pow_mul_eq_zero _ hsub
    · simp only [HahnSeries.coeff_zero]
      have hsplit : F = (Finset.range (k + 1)).image (fun n : ℕ => (n : ℤ)) ∪
          (Finset.Icc 1 (k + 1)).image (fun m : ℕ => -(m : ℤ)) := by
        ext z
        simp only [F, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hz
          by_cases h0 : 0 ≤ z
          · exact Or.inl ⟨z.toNat, by omega, by omega⟩
          · exact Or.inr ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨n, hn, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.range (k + 1)).image (fun n : ℕ => (n : ℤ)))
          ((Finset.Icc 1 (k + 1)).image (fun m : ℕ => -(m : ℤ))) := by
        rw [Finset.disjoint_left]
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
        rintro _ ⟨n, _, rfl⟩ ⟨m, hm, heq⟩
        omega
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
        Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_injective h))]
      -- Expand positive part via binomial theorem
      have hpos_sum : (∑ n ∈ Finset.range (k + 1), (f (n : ℤ)).coeff (k : ℤ)) =
          ∑ m ∈ Finset.Icc 1 (k + 1), ∑ j ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (m - 1) * (Nat.choose (m + j - 1) j : ℚ) *
              PowerSeries.coeff k (PowerSeries.X ^ (m * m - m + m * j) * B ^ j) := by
        have hexp : ∀ n ∈ Finset.range (k + 1),
            (f (n : ℤ)).coeff (k : ℤ) =
              ∑ j ∈ Finset.range (n + 1),
                (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) *
                  PowerSeries.coeff k (PowerSeries.X ^ (n + n * (n - j)) * B ^ j) := by
          intro n _
          rw [hpos n, LaurentSeries.coeff_coe_powerSeries, sub_eq_add_neg, add_pow, Finset.mul_sum,
            map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := by simp at hj; omega
          have hterm : PowerSeries.X ^ n *
              (B ^ j * (-PowerSeries.X ^ n) ^ (n - j) * (Nat.choose n j : PowerSeries ℚ)) =
              ((-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ)) •
                (PowerSeries.X ^ (n + n * (n - j)) * B ^ j) := by
            rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, Algebra.smul_def, map_mul, map_pow,
              map_neg, map_one, map_natCast]
            ring
          rw [hterm, PowerSeries.coeff_smul, smul_eq_mul]
        rw [Finset.sum_congr rfl hexp, Finset.sum_sigma', Finset.sum_sigma']
        let S₁ := (Finset.range (k + 1)).sigma fun n => Finset.range (n + 1)
        let S₂ := (Finset.Icc 1 (k + 1)).sigma fun _ => Finset.range (k + 1)
        let g₁ : (n : ℕ) × ℕ → ℚ := fun p =>
          (-1 : ℚ) ^ (p.1 - p.2) * (Nat.choose p.1 p.2 : ℚ) *
            PowerSeries.coeff k (PowerSeries.X ^ (p.1 + p.1 * (p.1 - p.2)) * B ^ p.2)
        let g₂ : (m : ℕ) × ℕ → ℚ := fun q =>
          (-1 : ℚ) ^ (q.1 - 1) * (Nat.choose (q.1 + q.2 - 1) q.2 : ℚ) *
            PowerSeries.coeff k (PowerSeries.X ^ (q.1 * q.1 - q.1 + q.1 * q.2) * B ^ q.2)
        change (∑ p ∈ S₁, g₁ p) = ∑ q ∈ S₂, g₂ q
        have hsub₂ : (∑ q ∈ S₂, g₂ q) =
            ∑ q ∈ S₂.filter (fun q => q.1 + q.2 - 1 ≤ k), g₂ q := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          rintro ⟨m, j⟩ hq hqf
          have hgt : k < m + j - 1 := by
            by_contra hle
            exact hqf (Finset.mem_filter.mpr ⟨hq, le_of_not_gt hle⟩)
          simp only [S₂, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
          have hm1 : 1 ≤ m := hq.1.1
          have hex : k < m * m - m + m * j := by
            obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
            have h1 : (r + 1) * (r + 1) - (r + 1) = r * (r + 1) := by
              have : (r + 1) * (r + 1) = r * (r + 1) + (r + 1) := by ring
              omega
            rw [h1]
            have hr1 : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (Nat.succ_pos r)
            have hj1 : j ≤ (r + 1) * j := Nat.le_mul_of_pos_left j (Nat.succ_pos r)
            omega
          simp only [g₂, coeff_X_pow_mul_eq_zero _ hex, mul_zero]
        rw [hsub₂]
        refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2 + 1, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.mem_Icc] at hp ⊢
          omega
        · rintro ⟨n₁, j₁⟩ hp₁ ⟨n₂, j₂⟩ hp₂ heq
          simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          have h1 : n₁ - j₁ + 1 = n₂ - j₂ + 1 := congr_arg Sigma.fst heq
          have h2 : j₁ = j₂ := eq_of_heq (Sigma.mk.inj heq).2
          subst h2
          have hn : n₁ = n₂ := by omega
          subst hn; rfl
        · rintro ⟨m, j⟩ hq
          simp only [S₂, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
            Finset.mem_range] at hq
          refine ⟨⟨m + j - 1, j⟩, ?_, ?_⟩
          · simp only [S₁, Finset.mem_sigma, Finset.mem_range]; omega
          · have : m + j - 1 - j + 1 = m := by omega
            simp only [this]
        · rintro ⟨n, j⟩ hp
          simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hp
          have hjn : j ≤ n := by omega
          set r := n - j
          have hn : n = r + j := by omega
          have hex : n + n * r = (r + 1) * (r + 1) - (r + 1) + (r + 1) * j := by
            have h1 : (r + 1) * (r + 1) = r * (r + 1) + (r + 1) := by ring
            rw [h1, Nat.add_sub_cancel, hn]
            ring
          have he1 : n - j + 1 - 1 = r := by omega
          have he2 : n - j + 1 + j - 1 = n := by omega
          have hex' : n + n * r =
              (n - j + 1) * (n - j + 1) - (n - j + 1) + (n - j + 1) * j := by
            simpa [show n - j = r from rfl] using hex
          dsimp only [g₁, g₂]
          rw [he1, he2, hex', show n - j = r from rfl]
      -- Expand negative part via geometric binomial series
      have hneg_sum : (∑ m ∈ Finset.Icc 1 (k + 1), (f (-(m : ℤ))).coeff (k : ℤ)) =
          ∑ m ∈ Finset.Icc 1 (k + 1), ∑ j ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ m * (Nat.choose (m + j - 1) j : ℚ) *
              PowerSeries.coeff k (PowerSeries.X ^ (m * m - m + m * j) * B ^ j) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [hneg m hm1, LaurentSeries.coeff_coe_powerSeries,
          show (-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * m - m) *
              ((1 - PowerSeries.X ^ m * B)⁻¹) ^ m =
            (-1 : ℚ) ^ m • (PowerSeries.X ^ (m * m - m) *
              ((1 - PowerSeries.X ^ m * B)⁻¹) ^ m) by
            rw [Algebra.smul_def, map_pow, map_neg, map_one]; ring,
          PowerSeries.coeff_smul, smul_eq_mul]
        have hU : PowerSeries.constantCoeff (PowerSeries.X ^ m * B) = 0 := by
          have hm0 : m ≠ 0 := by omega
          simp [map_pow, PowerSeries.constantCoeff_X, hm0]
        by_cases hle : m * m - m ≤ k
        · rw [PowerSeries.coeff_X_pow_mul', if_pos hle,
            geom_inv_pow_coeff (PowerSeries.X ^ m * B) hU m (k - (m * m - m)) hm1, Finset.mul_sum]
          have hext : (∑ j ∈ Finset.range (k - (m * m - m) + 1),
              (-1 : ℚ) ^ m * ((Nat.choose (m + j - 1) j : ℚ) *
                PowerSeries.coeff (k - (m * m - m)) ((PowerSeries.X ^ m * B) ^ j))) =
              ∑ j ∈ Finset.range (k + 1),
                (-1 : ℚ) ^ m * ((Nat.choose (m + j - 1) j : ℚ) *
                  PowerSeries.coeff (k - (m * m - m)) ((PowerSeries.X ^ m * B) ^ j)) := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
            simp only [Finset.mem_range, not_lt] at hj
            rw [coeff_pow_eq_zero_of_constantCoeff_zero hU hj, mul_zero, mul_zero]
          rw [hext]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc]
          congr 1
          rw [mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul',
            PowerSeries.coeff_X_pow_mul']
          by_cases hmj : m * j ≤ k - (m * m - m)
          · rw [if_pos hmj, if_pos (by omega),
              show k - (m * m - m + m * j) = k - (m * m - m) - m * j by omega]
          · rw [if_neg hmj, if_neg (by omega)]
        · rw [PowerSeries.coeff_X_pow_mul', if_neg hle, mul_zero]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [coeff_X_pow_mul_eq_zero _ (by omega), mul_zero]
      rw [hpos_sum, hneg_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpow : (-1 : ℚ) ^ m = -((-1 : ℚ) ^ (m - 1)) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      ring
  · have hk' : k < 0 := lt_of_not_ge hk
    refine ⟨∅, ?_, by simp⟩
    intro n _
    cases n with
    | ofNat m =>
        change (f (m : ℤ)).coeff k = 0
        rw [hpos m]
        exact coe_ps_coeff_neg _ hk'
    | negSucc r =>
        change (f (Int.negSucc r)).coeff k = 0
        rw [show (Int.negSucc r : ℤ) = -((r + 1 : ℕ) : ℤ) by omega, hneg (r + 1) (Nat.succ_pos r)]
        exact coe_ps_coeff_neg _ hk'

/-- All five companion bilateral identities (2)–(6) of Paul D. Hanna (OEIS A363574) for the
generating function `A(x)` satisfying `SatisfiesTheta4Eq A`. -/
theorem hanna_companion_identities (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    HasFormalBilateralSum
      (fun n : ℤ => (-1 : ℚ) ^ (n + 1) * laurentX ^ (n ^ 2) *
        (1 - 2 * toLaurentQ A * laurentX ^ n) ^ (-(n + 1)))
      (toLaurentQ theta4Series) ∧
    HasFormalBilateralSum
      (fun n : ℤ => laurentX ^ (2 * n) * (2 * toLaurentQ A - laurentX ^ n) ^ (n - 1))
      (2 * toLaurentQ A * toLaurentQ theta4Series) ∧
    HasFormalBilateralSum
      (fun n : ℤ => (-1 : ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) *
        (1 - 2 * toLaurentQ A * laurentX ^ n) ^ (-(n + 1)))
      (2 * toLaurentQ A * toLaurentQ theta4Series) ∧
    HasFormalBilateralSum
      (fun n : ℤ => laurentX ^ n * (2 * toLaurentQ A - laurentX ^ n) ^ n) 0 ∧
    HasFormalBilateralSum
      (fun n : ℤ => (-1 : ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) *
        (1 - 2 * toLaurentQ A * laurentX ^ n) ^ (-n)) 0 := by
  have h1 : HasFormalBilateralSum (bilateralSummand A) (toLaurentQ theta4Series) :=
    (satisfiesTheta4Eq_iff A).mp hA
  have hcA : PowerSeries.constantCoeff A = 1 :=
    constantCoeff_eq_one_of_satisfies (by simp [theta4Series]) h1
  let B : PowerSeries ℚ := 2 * PowerSeries.map (Int.castRingHom ℚ) A
  have hB : 2 * toLaurentQ A = (B : LaurentSeries ℚ) := by
    simp only [toLaurentQ, B, map_mul, map_ofNat]
  have hlx : laurentX ≠ 0 := by simp [laurentX]
  have hfactor : ∀ n : ℤ, 2 * toLaurentQ A - laurentX ^ n =
      (-1 : ℚ) * laurentX ^ n * (1 - 2 * toLaurentQ A * laurentX ^ (-n)) := by
    intro n
    have hxn : laurentX ^ n * laurentX ^ (-n) = 1 := by
      rw [← zpow_add₀ hlx, add_neg_cancel, zpow_zero]
    calc
      2 * toLaurentQ A - laurentX ^ n
          = 2 * toLaurentQ A * (laurentX ^ n * laurentX ^ (-n)) - laurentX ^ n := by
            rw [hxn, mul_one]
      _ = (-1 : ℚ) * laurentX ^ n * (1 - 2 * toLaurentQ A * laurentX ^ (-n)) := by ring
  have hmul_zpow : ∀ (n e : ℤ),
      ((-1 : ℚ) * laurentX ^ n * (1 - 2 * toLaurentQ A * laurentX ^ (-n))) ^ e =
        (-1 : ℚ) ^ e * laurentX ^ (n * e) *
          (1 - 2 * toLaurentQ A * laurentX ^ (-n)) ^ e := by
    intro n e
    have hcomm1 : Commute ((-1 : ℚ) : LaurentSeries ℚ) (laurentX ^ n) := Commute.all _ _
    have hcomm2 : Commute ((-1 : ℚ) * laurentX ^ n)
        (1 - 2 * toLaurentQ A * laurentX ^ (-n)) := Commute.all _ _
    rw [hcomm2.mul_zpow, hcomm1.mul_zpow, ← zpow_mul]
  have hneg1_inv : ∀ m : ℤ, (-1 : LaurentSeries ℚ) ^ (-m) = (-1 : LaurentSeries ℚ) ^ m := by
    intro m
    rw [zpow_neg]
    rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have : (-1 : LaurentSeries ℚ) ^ (r + r) = 1 := by rw [zpow_add₀ (by simp), ← mul_zpow]; simp
      simp [this]
    · have : (-1 : LaurentSeries ℚ) ^ (2 * r + 1) = -1 := by
        rw [zpow_add₀ (by simp), zpow_one, mul_comm (2 : ℤ) r, zpow_mul',
          show (-1 : LaurentSeries ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
      rw [this, inv_eq_of_mul_eq_one_right (show (-1 : LaurentSeries ℚ) * (-1) = 1 by norm_num)]
  have hf2 : HasFormalBilateralSum
      (fun n : ℤ => (-1 : ℚ) ^ (n + 1) * laurentX ^ (n ^ 2) *
        (1 - 2 * toLaurentQ A * laurentX ^ n) ^ (-(n + 1)))
      (toLaurentQ theta4Series) := by
    refine hasFormalBilateralSum_congr ?_ (hasFormalBilateralSum_neg_index h1)
    intro n
    unfold bilateralSummand
    rw [hfactor (-n), show -n - 1 = -(n + 1) by ring, hmul_zpow (-n) (-(n + 1)), neg_neg,
      show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp, hneg1_inv (n + 1)]
    have hex : laurentX ^ (-n) * ((-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (-n * -(n + 1))) =
        (-1 : ℚ) ^ (n + 1) * laurentX ^ (n ^ 2) := by
      rw [show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp]
      calc
        laurentX ^ (-n) * ((-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (-n * -(n + 1)))
            = (-1 : LaurentSeries ℚ) ^ (n + 1) *
                (laurentX ^ (-n) * laurentX ^ (-n * -(n + 1))) := by ring
        _ = (-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (-n + -n * -(n + 1)) := by
            rw [← zpow_add₀ hlx]
        _ = (-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (n ^ 2) := by congr 2; ring
    rw [← mul_assoc, hex, show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp]
  have hf5 : HasFormalBilateralSum
      (fun n : ℤ => laurentX ^ n * (2 * toLaurentQ A - laurentX ^ n) ^ n) 0 := by
    simpa [hB] using bilateral_vanishing_identity B
  have hsupp1 : ∀ n : ℤ, ∀ k : ℤ, k < 0 → (bilateralSummand A n).coeff k = 0 := by
    intro n k hk
    rw [bilateralSummand_eq_toLaurentQ A hcA n]
    exact coe_ps_coeff_neg _ hk
  have hf3 : HasFormalBilateralSum
      (fun n : ℤ => laurentX ^ (2 * n) * (2 * toLaurentQ A - laurentX ^ n) ^ (n - 1))
      (2 * toLaurentQ A * toLaurentQ theta4Series) := by
    have hmul := hasFormalBilateralSum_mul_left B hsupp1 h1
    rw [← hB] at hmul
    have hsub := hasFormalBilateralSum_sub hmul hf5
    rw [sub_zero] at hsub
    refine hasFormalBilateralSum_congr ?_ hsub
    intro n
    have hbase : 2 * toLaurentQ A - laurentX ^ n ≠ 0 := by
      intro hz
      have hxeq : (B : LaurentSeries ℚ) = laurentX ^ n := by rw [← hB]; exact sub_eq_zero.mp hz
      by_cases hn0 : n = 0
      · subst hn0
        have hc := congr_arg (fun L : LaurentSeries ℚ => L.coeff 0) hxeq
        rw [zpow_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          LaurentSeries.coeff_coe_powerSeries] at hc
        rw [PowerSeries.coeff_zero_eq_constantCoeff] at hc
        simp [B, map_ofNat, constantCoeff_map_int, hcA] at hc
      · have hc := congr_arg (fun L : LaurentSeries ℚ => L.coeff 0) hxeq
        rw [laurentX_zpow, HahnSeries.coeff_single_of_ne (Ne.symm hn0),
          show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries] at hc
        rw [PowerSeries.coeff_zero_eq_constantCoeff] at hc
        simp [B, map_ofNat, constantCoeff_map_int, hcA] at hc
    unfold bilateralSummand
    have hpow : (2 * toLaurentQ A - laurentX ^ n) ^ n =
        (2 * toLaurentQ A - laurentX ^ n) * (2 * toLaurentQ A - laurentX ^ n) ^ (n - 1) := by
      rw [← zpow_one_add₀ hbase, show 1 + (n - 1) = n by ring]
    have hx2 : laurentX ^ (2 * n) = laurentX ^ n * laurentX ^ n := by
      rw [← zpow_add₀ hlx, two_mul]
    rw [hpow, hx2]
    ring
  have hf4 : HasFormalBilateralSum
      (fun n : ℤ => (-1 : ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) *
        (1 - 2 * toLaurentQ A * laurentX ^ n) ^ (-(n + 1)))
      (2 * toLaurentQ A * toLaurentQ theta4Series) := by
    refine hasFormalBilateralSum_congr ?_ (hasFormalBilateralSum_neg_index hf3)
    intro n
    rw [hfactor (-n), show -n - 1 = -(n + 1) by ring, hmul_zpow (-n) (-(n + 1)), neg_neg,
      show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp, hneg1_inv (n + 1)]
    have hex : laurentX ^ (2 * -n) *
          ((-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (-n * -(n + 1))) =
        (-1 : ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) := by
      rw [show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp]
      calc
        laurentX ^ (2 * -n) * ((-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (-n * -(n + 1)))
            = (-1 : LaurentSeries ℚ) ^ (n + 1) *
                (laurentX ^ (2 * -n) * laurentX ^ (-n * -(n + 1))) := by ring
        _ = (-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (2 * -n + -n * -(n + 1)) := by
            rw [← zpow_add₀ hlx]
        _ = (-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) := by congr 2; ring
    rw [← mul_assoc, hex, show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp]
  have hf6 : HasFormalBilateralSum
      (fun n : ℤ => (-1 : ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) *
        (1 - 2 * toLaurentQ A * laurentX ^ n) ^ (-n)) 0 := by
    have hfn := hasFormalBilateralSum_neg (hasFormalBilateralSum_neg_index hf5)
    rw [neg_zero] at hfn
    refine hasFormalBilateralSum_congr ?_ hfn
    intro n
    rw [hfactor (-n), hmul_zpow (-n) (-n), neg_neg,
      show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp, hneg1_inv n]
    have h1 : -((-1 : LaurentSeries ℚ) ^ n) = (-1 : LaurentSeries ℚ) ^ (n + 1) := by
      rw [zpow_add₀ (by simp), zpow_one]
      ring
    have hex : -(laurentX ^ (-n) * ((-1 : LaurentSeries ℚ) ^ n * laurentX ^ (-n * -n))) =
        (-1 : ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) := by
      rw [show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp]
      calc
        -(laurentX ^ (-n) * ((-1 : LaurentSeries ℚ) ^ n * laurentX ^ (-n * -n)))
            = (-((-1 : LaurentSeries ℚ) ^ n)) *
                (laurentX ^ (-n) * laurentX ^ (-n * -n)) := by ring
        _ = (-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (-n + -n * -n) := by
            rw [h1, ← zpow_add₀ hlx]
        _ = (-1 : LaurentSeries ℚ) ^ (n + 1) * laurentX ^ (n * (n - 1)) := by congr 2; ring
    rw [← mul_assoc, ← neg_mul, hex, show ((-1 : ℚ) : LaurentSeries ℚ) = -1 by simp]
  exact ⟨hf2, hf3, hf4, hf5, hf6⟩

/-! ## Section 3: Modulo-8 bilateral collapse, unique solvability, and master congruences -/

private lemma modEq_of_eq {M a b : ℤ} (h : a = b) : a ≡ b [ZMOD M] :=
  h ▸ Int.ModEq.rfl

private def SeriesModEq (M : ℤ) (P Q : PowerSeries ℤ) : Prop :=
  ∀ d : ℕ, PowerSeries.coeff d P ≡ PowerSeries.coeff d Q [ZMOD M]

private lemma seriesModEq_iff_dvd (M : ℤ) (P Q : PowerSeries ℤ) :
    SeriesModEq M P Q ↔ ∀ d : ℕ, M ∣ PowerSeries.coeff d (P - Q) := by
  simp only [SeriesModEq, Int.modEq_iff_dvd, map_sub]
  exact forall_congr' fun d => by
    rw [← dvd_neg, neg_sub]

private lemma seriesModEq_refl (M : ℤ) (P : PowerSeries ℤ) : SeriesModEq M P P :=
  fun _ => Int.ModEq.rfl

private lemma seriesModEq_symm {M : ℤ} {P Q : PowerSeries ℤ} (h : SeriesModEq M P Q) :
    SeriesModEq M Q P :=
  fun d => (h d).symm

private lemma seriesModEq_trans {M : ℤ} {P Q R : PowerSeries ℤ}
    (h₁ : SeriesModEq M P Q) (h₂ : SeriesModEq M Q R) : SeriesModEq M P R :=
  fun d => (h₁ d).trans (h₂ d)

private lemma seriesModEq_of_dvd {M N : ℤ} (hMN : M ∣ N) {P Q : PowerSeries ℤ}
    (h : SeriesModEq N P Q) : SeriesModEq M P Q :=
  fun d => Int.ModEq.of_dvd hMN (h d)

private lemma seriesModEq_add {M : ℤ} {P₁ Q₁ P₂ Q₂ : PowerSeries ℤ}
    (h₁ : SeriesModEq M P₁ Q₁) (h₂ : SeriesModEq M P₂ Q₂) :
    SeriesModEq M (P₁ + P₂) (Q₁ + Q₂) :=
  fun d => by simpa [map_add] using (h₁ d).add (h₂ d)

private lemma seriesModEq_sub {M : ℤ} {P₁ Q₁ P₂ Q₂ : PowerSeries ℤ}
    (h₁ : SeriesModEq M P₁ Q₁) (h₂ : SeriesModEq M P₂ Q₂) :
    SeriesModEq M (P₁ - P₂) (Q₁ - Q₂) :=
  fun d => by simpa [map_sub] using (h₁ d).sub (h₂ d)

private lemma seriesModEq_neg {M : ℤ} {P Q : PowerSeries ℤ} (h : SeriesModEq M P Q) :
    SeriesModEq M (-P) (-Q) :=
  fun d => by simpa [map_neg] using (h d).neg

private lemma seriesModEq_mul {M : ℤ} {P₁ Q₁ P₂ Q₂ : PowerSeries ℤ}
    (h₁ : SeriesModEq M P₁ Q₁) (h₂ : SeriesModEq M P₂ Q₂) :
    SeriesModEq M (P₁ * P₂) (Q₁ * Q₂) := by
  intro d
  simp only [PowerSeries.coeff_mul]
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun p _ => ?_
  rw [← Int.modEq_iff_dvd]
  exact (h₁ p.1).mul (h₂ p.2)

private lemma seriesModEq_const_mul {M : ℤ} (c : ℤ) {P Q : PowerSeries ℤ}
    (h : SeriesModEq M P Q) : SeriesModEq (c * M) ((c : PowerSeries ℤ) * P)
      ((c : PowerSeries ℤ) * Q) := by
  rw [seriesModEq_iff_dvd] at h ⊢
  intro d
  have hc : PowerSeries.coeff d ((c : PowerSeries ℤ) * (P - Q)) =
      c * PowerSeries.coeff d (P - Q) := by
    rw [show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C_mul]
  rw [← mul_sub, hc]
  exact mul_dvd_mul_left c (h d)

private lemma seriesModEq_pow {M : ℤ} {P Q : PowerSeries ℤ} (h : SeriesModEq M P Q) :
    ∀ k : ℕ, SeriesModEq M (P ^ k) (Q ^ k)
  | 0 => seriesModEq_refl M 1
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact seriesModEq_mul (seriesModEq_pow h k) h

private lemma seriesModEq_zero_of_mul_dvd (c : ℤ) (P : PowerSeries ℤ) :
    SeriesModEq c ((c : PowerSeries ℤ) * P) 0 := by
  rw [seriesModEq_iff_dvd]
  intro d
  rw [sub_zero, show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C_mul]
  exact dvd_mul_right c _

private lemma inv_one_sub_two_mod_eight (V : PowerSeries ℤ)
    (hV : PowerSeries.constantCoeff V = 0) :
    SeriesModEq 8 (PowerSeries.invOfUnit (1 - 2 * V) 1) (1 + 2 * V + 4 * V ^ 2) := by
  let U := PowerSeries.invOfUnit (1 - 2 * V) 1
  have hmul : (1 - 2 * V) * U = 1 :=
    PowerSeries.mul_invOfUnit (1 - 2 * V) 1 (by simp [hV])
  have hprod : (1 - 2 * V) * (1 + 2 * V + 4 * V ^ 2) = 1 - 8 * V ^ 3 := by ring
  have hdiff : U - (1 + 2 * V + 4 * V ^ 2) = 8 * (V ^ 3 * U) := by
    calc
      U - (1 + 2 * V + 4 * V ^ 2)
          = U - ((1 - 2 * V) * U) * (1 + 2 * V + 4 * V ^ 2) := by rw [hmul, one_mul]
      _ = U * (1 - (1 - 2 * V) * (1 + 2 * V + 4 * V ^ 2)) := by ring
      _ = U * (1 - (1 - 8 * V ^ 3)) := by rw [hprod]
      _ = 8 * (V ^ 3 * U) := by ring
  rw [seriesModEq_iff_dvd]
  intro d
  rw [hdiff, show (8 : PowerSeries ℤ) = PowerSeries.C 8 by simp, PowerSeries.coeff_C_mul]
  exact dvd_mul_right 8 _

private lemma one_add_two_pow_mod_eight (V : PowerSeries ℤ) (m : ℕ) :
    SeriesModEq 8 ((1 + 2 * V + 4 * V ^ 2) ^ m)
      (1 + 2 * (m : PowerSeries ℤ) * V +
        4 * (Nat.choose (m + 1) 2 : PowerSeries ℤ) * V ^ 2) := by
  induction m with
  | zero =>
      have hz : 1 + 2 * ((0 : ℕ) : PowerSeries ℤ) * V +
          4 * (Nat.choose 1 2 : PowerSeries ℤ) * V ^ 2 = 1 := by
        simp
      rw [pow_zero, hz]
      exact seriesModEq_refl 8 1
  | succ k ih =>
      rw [pow_succ]
      have hstep := seriesModEq_mul ih (seriesModEq_refl 8 (1 + 2 * V + 4 * V ^ 2))
      refine seriesModEq_trans hstep ?_
      have hch : Nat.choose (k + 2) 2 = Nat.choose (k + 1) 2 + (k + 1) := by
        rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, add_comm]
      rw [seriesModEq_iff_dvd]
      intro d
      have halg : (1 + 2 * (k : PowerSeries ℤ) * V +
            4 * (Nat.choose (k + 1) 2 : PowerSeries ℤ) * V ^ 2) * (1 + 2 * V + 4 * V ^ 2) -
          (1 + 2 * ((k + 1 : ℕ) : PowerSeries ℤ) * V +
            4 * (Nat.choose (k + 2) 2 : PowerSeries ℤ) * V ^ 2) =
          8 * (((k : PowerSeries ℤ) + (Nat.choose (k + 1) 2 : PowerSeries ℤ)) * V ^ 3 +
            2 * (Nat.choose (k + 1) 2 : PowerSeries ℤ) * V ^ 4) := by
        rw [hch]
        push_cast
        ring
      rw [halg, show (8 : PowerSeries ℤ) = PowerSeries.C 8 by simp, PowerSeries.coeff_C_mul]
      exact dvd_mul_right 8 _

private lemma pos_branch_mod_eight (A : PowerSeries ℤ) (k : ℕ) :
    SeriesModEq 8 (PowerSeries.X ^ (k + 1) * (2 * A - PowerSeries.X ^ (k + 1)) ^ k)
      ((-1 : PowerSeries ℤ) ^ k * PowerSeries.X ^ ((k + 1) ^ 2) +
        (if 1 ≤ k then
          2 * (k : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (k - 1) * A *
            PowerSeries.X ^ (k * (k + 1))
         else 0) +
        (if 2 ≤ k then
          4 * (Nat.choose k 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (k - 2) * A ^ 2 *
            PowerSeries.X ^ ((k - 1) * (k + 1))
         else 0)) := by
  let Y : PowerSeries ℤ := -PowerSeries.X ^ (k + 1)
  have hexp : (2 * A - PowerSeries.X ^ (k + 1)) ^ k =
      ∑ j ∈ Finset.range (k + 1), (2 * A) ^ j * Y ^ (k - j) * (Nat.choose k j : PowerSeries ℤ) := by
    rw [sub_eq_add_neg, add_pow]
  rw [seriesModEq_iff_dvd]
  intro d
  have htail : ∀ j : ℕ, 3 ≤ j →
      8 ∣ PowerSeries.coeff d
        (PowerSeries.X ^ (k + 1) * ((2 * A) ^ j * Y ^ (k - j) *
          (Nat.choose k j : PowerSeries ℤ))) := by
    intro j hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 3 := ⟨j - 3, by omega⟩
    have h8 : PowerSeries.X ^ (k + 1) * ((2 * A) ^ (r + 3) * Y ^ (k - (r + 3)) *
        (Nat.choose k (r + 3) : PowerSeries ℤ)) =
        PowerSeries.C 8 * (PowerSeries.X ^ (k + 1) * ((2 : PowerSeries ℤ) ^ r * A ^ (r + 3) *
          Y ^ (k - (r + 3)) * (Nat.choose k (r + 3) : PowerSeries ℤ))) := by
      rw [show PowerSeries.C (8 : ℤ) = 8 by simp, pow_add (2 * A) r 3, mul_pow 2 A r, mul_pow 2 A 3]
      ring
    rw [h8, PowerSeries.coeff_C_mul]
    exact dvd_mul_right 8 _
  have hY : ∀ m : ℕ, Y ^ m = (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ ((k + 1) * m) := by
    intro m
    dsimp only [Y]
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rcases k with _ | _ | r
  · simp
  · simp only [Nat.reduceAdd, pow_one, le_refl, ↓reduceIte, Nat.cast_one, mul_one, Nat.sub_self,
      pow_zero, Nat.reduceMul, show ¬(2 ≤ 1) by omega, add_zero, map_sub]
    have hid : (PowerSeries.X : PowerSeries ℤ) ^ 2 * (2 * A - PowerSeries.X ^ 2) -
        ((-1 : PowerSeries ℤ) * PowerSeries.X ^ (2 ^ 2) + 2 * A * PowerSeries.X ^ 2) = 0 := by ring
    rw [← map_sub, hid, map_zero]
    exact dvd_zero 8
  · rw [hexp, Finset.mul_sum]
    have hsplit : Finset.range (r + 2 + 1) =
        insert 0 (insert 1 (insert 2 (Finset.Ico 3 (r + 3)))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    have ht0 : PowerSeries.X ^ (r + 3) * ((2 * A) ^ 0 * Y ^ (r + 2 - 0) *
        (Nat.choose (r + 2) 0 : PowerSeries ℤ)) =
        (-1 : PowerSeries ℤ) ^ (r + 2) * PowerSeries.X ^ ((r + 3) ^ 2) := by
      rw [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        hY (r + 2), ← mul_assoc, mul_comm (PowerSeries.X ^ (r + 3)), mul_assoc, ← pow_add]
      congr 2
      ring
    have ht1 : PowerSeries.X ^ (r + 3) * ((2 * A) ^ 1 * Y ^ (r + 2 - 1) *
        (Nat.choose (r + 2) 1 : PowerSeries ℤ)) =
        2 * ((r + 2 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + 1) * A *
          PowerSeries.X ^ ((r + 2) * (r + 3)) := by
      rw [show r + 2 - 1 = r + 1 by omega, pow_one, Nat.choose_one_right, hY (r + 1)]
      have hx : PowerSeries.X ^ (r + 3) * PowerSeries.X ^ ((r + 3) * (r + 1)) =
          (PowerSeries.X : PowerSeries ℤ) ^ ((r + 2) * (r + 3)) := by
        rw [← pow_add]
        congr 1
        ring
      calc
        PowerSeries.X ^ (r + 3) * (2 * A * ((-1) ^ (r + 1) * PowerSeries.X ^ ((r + 3) * (r + 1))) *
            ((r + 2 : ℕ) : PowerSeries ℤ))
            = 2 * ((r + 2 : ℕ) : PowerSeries ℤ) * (-1) ^ (r + 1) * A *
                (PowerSeries.X ^ (r + 3) * PowerSeries.X ^ ((r + 3) * (r + 1))) := by ring
        _ = _ := by rw [hx]
    have ht2 : PowerSeries.X ^ (r + 3) * ((2 * A) ^ 2 * Y ^ (r + 2 - 2) *
        (Nat.choose (r + 2) 2 : PowerSeries ℤ)) =
        4 * (Nat.choose (r + 2) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ r * A ^ 2 *
          PowerSeries.X ^ ((r + 1) * (r + 3)) := by
      rw [Nat.add_sub_cancel, hY r]
      have hx : PowerSeries.X ^ (r + 3) * PowerSeries.X ^ ((r + 3) * r) =
          (PowerSeries.X : PowerSeries ℤ) ^ ((r + 1) * (r + 3)) := by
        rw [← pow_add]
        congr 1
        ring
      calc
        PowerSeries.X ^ (r + 3) * ((2 * A) ^ 2 * ((-1) ^ r * PowerSeries.X ^ ((r + 3) * r)) *
            (Nat.choose (r + 2) 2 : PowerSeries ℤ))
            = 4 * (Nat.choose (r + 2) 2 : PowerSeries ℤ) * (-1) ^ r * A ^ 2 *
                (PowerSeries.X ^ (r + 3) * PowerSeries.X ^ ((r + 3) * r)) := by ring
        _ = _ := by rw [hx]
    have h1 : 1 ≤ r + 2 := by omega
    have h2 : 2 ≤ r + 2 := by omega
    have hr1 : r + 2 + 1 = r + 3 := rfl
    rw [if_pos h1, if_pos h2, ht0, ht1, ht2]
    simp only [Nat.add_sub_cancel]
    have hcan : ∀ a b c u : PowerSeries ℤ, a + (b + (c + u)) - (a + b + c) = u := by
      intros; ring
    simp only [show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
      show r + 2 - 2 = r from rfl]
    rw [hcan, map_sum]
    exact Finset.dvd_sum fun j hj => htail j (Finset.mem_Ico.mp hj).1

private lemma neg_branch_mod_eight (A : PowerSeries ℤ) (m : ℕ) (hm : 1 ≤ m) :
    SeriesModEq 8
      ((-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2) *
        PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ m * A) 1 ^ (m + 1))
      ((-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2) +
        2 * ((m + 1 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A *
          PowerSeries.X ^ (m * (m + 1)) +
        4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2))) := by
  let V : PowerSeries ℤ := PowerSeries.X ^ m * A
  have hV : PowerSeries.constantCoeff V = 0 := by
    have hm0 : m ≠ 0 := by omega
    simp [V, map_pow, PowerSeries.constantCoeff_X, hm0]
  have h1 : 1 - 2 * PowerSeries.X ^ m * A = 1 - 2 * V := by simp [V]; ring
  rw [h1]
  have hinv := seriesModEq_trans
    (seriesModEq_pow (inv_one_sub_two_mod_eight V hV) (m + 1))
    (one_add_two_pow_mod_eight V (m + 1))
  have hmul := seriesModEq_mul
    (seriesModEq_refl 8 ((-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2))) hinv
  refine seriesModEq_trans hmul ?_
  have heq : (-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2) *
      (1 + 2 * ((m + 1 : ℕ) : PowerSeries ℤ) * V +
        4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * V ^ 2) =
      (-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2) +
        2 * ((m + 1 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A *
          PowerSeries.X ^ (m * (m + 1)) +
        4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2)) := by
    have hx1 : (PowerSeries.X : PowerSeries ℤ) ^ (m ^ 2) * PowerSeries.X ^ m =
        PowerSeries.X ^ (m * (m + 1)) := by rw [← pow_add]; congr 1; ring
    have hx2 : (PowerSeries.X : PowerSeries ℤ) ^ (m ^ 2) * (PowerSeries.X ^ m) ^ 2 =
        PowerSeries.X ^ (m * (m + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    simp only [V]
    calc
      (-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2) *
          (1 + 2 * ((m + 1 : ℕ) : PowerSeries ℤ) * (PowerSeries.X ^ m * A) +
            4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * (PowerSeries.X ^ m * A) ^ 2)
          = (-1) ^ (m + 1) * PowerSeries.X ^ (m ^ 2) +
              2 * ((m + 1 : ℕ) : PowerSeries ℤ) * (-1) ^ (m + 1) * A *
                (PowerSeries.X ^ (m ^ 2) * PowerSeries.X ^ m) +
              4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * (-1) ^ (m + 1) * A ^ 2 *
                (PowerSeries.X ^ (m ^ 2) * (PowerSeries.X ^ m) ^ 2) := by ring
      _ = _ := by rw [hx1, hx2]
  rw [heq]
  exact seriesModEq_refl 8 _

private lemma coeff_stretch_jacobiCube (d : ℕ) :
    PowerSeries.coeff d (stretchSeries 2 jacobiCube) =
      ∑ m ∈ Finset.range (d + 1),
        if m * (m + 1) = d then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0 := by
  simp only [stretchSeries, jacobiCube, PowerSeries.coeff_mk]
  have heven : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m =>
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  by_cases h2 : 2 ∣ d
  · rw [if_pos h2]
    have hs : (∑ m ∈ Finset.range (d / 2 + 1),
          if m * (m + 1) / 2 = d / 2 then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0) =
        ∑ m ∈ Finset.range (d + 1),
          if m * (m + 1) / 2 = d / 2 then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
      simp only [Finset.mem_range, not_lt] at hm
      rw [if_neg]
      have hmr := heven m
      have hdm : d / 2 + 1 ≤ m := by omega
      have h1 : 2 * m ≤ m * (m + 1) := by
        have : 2 ≤ m + 1 := by omega
        nlinarith
      omega
    rw [hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hiff : m * (m + 1) / 2 = d / 2 ↔ m * (m + 1) = d := by
      obtain ⟨r, rfl⟩ := h2
      have hmr := heven m
      omega
    simp [hiff]
  · rw [if_neg h2]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    rintro rfl
    exact h2 (Nat.even_mul_succ_self m).two_dvd

private lemma coeff_stretch_gaussPsi (s d : ℕ) (hs : 1 ≤ s) :
    PowerSeries.coeff d (stretchSeries (2 * s) gaussPsi) =
      ∑ m ∈ Finset.range (d + 1), if s * (m * (m + 1)) = d then (1 : ℤ) else 0 := by
  simp only [stretchSeries, gaussPsi, PowerSeries.coeff_mk]
  have heven : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m =>
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  by_cases hdiv : 2 * s ∣ d
  · rw [if_pos hdiv]
    obtain ⟨r, rfl⟩ := hdiv
    have hsub : (∑ m ∈ Finset.range (2 * s * r / (2 * s) + 1),
        if m * (m + 1) / 2 = 2 * s * r / (2 * s) then (1 : ℤ) else 0) =
        ∑ m ∈ Finset.range (2 * s * r + 1),
          if m * (m + 1) / 2 = r then (1 : ℤ) else 0 := by
      rw [Nat.mul_div_cancel_left r (by omega)]
      refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun m _ hm => ?_
      simp only [Finset.mem_range, not_lt] at hm
      rw [if_neg]
      have hmr := heven m
      have : 2 * r < m * (m + 1) := by nlinarith
      omega
    rw [hsub]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hiff : m * (m + 1) / 2 = r ↔ s * (m * (m + 1)) = 2 * s * r := by
      have hmr := heven m
      constructor
      · intro h
        have : m * (m + 1) = 2 * r := by omega
        rw [this]
        ring
      · intro h
        have : m * (m + 1) = 2 * r := mul_left_cancel₀ (by omega : s ≠ 0) (by linarith)
        omega
    simp [hiff]
  · rw [if_neg hdiv]
    symm
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]
    rintro rfl
    apply hdiv
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
    exact ⟨t, by rw [ht]; ring⟩

private lemma neg_one_pow_pred_eq_succ (m : ℕ) (hm : 1 ≤ m) :
    (-1 : PowerSeries ℤ) ^ (m - 1) = (-1 : PowerSeries ℤ) ^ (m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, show r + 1 + 1 = r + 2 from rfl, pow_add]
  simp

private lemma neg_one_int_pow_succ (m : ℕ) : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by
  rw [pow_succ]; ring

private lemma bilateral_mod8_pos (A : PowerSeries ℤ) (d : ℕ) :
    (∑ k ∈ Finset.range d, PowerSeries.coeff d (intBilateralTerm A ((k + 1 : ℕ) : ℤ))) ≡
    (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        ((-1 : PowerSeries ℤ) ^ (m - 1) * PowerSeries.X ^ (m ^ 2))) +
    (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (2 * (m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m - 1) * A *
          PowerSeries.X ^ (m * (m + 1)))) +
    (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (4 * (Nat.choose (m + 1) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m - 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2)))) [ZMOD 8] := by
  have h1 : (∑ k ∈ Finset.range d, PowerSeries.coeff d (intBilateralTerm A ((k + 1 : ℕ) : ℤ))) ≡
      (∑ k ∈ Finset.range d, PowerSeries.coeff d
          ((-1 : PowerSeries ℤ) ^ k * PowerSeries.X ^ ((k + 1) ^ 2))) +
      (∑ k ∈ Finset.range d, PowerSeries.coeff d
          (if 1 ≤ k then 2 * (k : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (k - 1) * A *
            PowerSeries.X ^ (k * (k + 1)) else 0)) +
      (∑ k ∈ Finset.range d, PowerSeries.coeff d
          (if 2 ≤ k then 4 * (Nat.choose k 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (k - 2) *
            A ^ 2 * PowerSeries.X ^ ((k - 1) * (k + 1)) else 0)) [ZMOD 8] := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.modEq_iff_dvd,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← Int.modEq_iff_dvd, ← map_add, ← map_add]
    exact pos_branch_mod_eight A k d
  refine h1.trans (modEq_of_eq ?_)
  congr 1
  · congr 1
    · refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => by simp at hk ⊢; omega)
        (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩)
        (fun k _ => by simp)
    · rcases d with _ | d'
      · simp
      · rw [Finset.sum_range_succ']
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, map_zero, add_zero,
          show ∀ k : ℕ, 1 ≤ k + 1 from fun k => Nat.succ_pos k, Nat.add_sub_cancel]
        have hbij : (∑ k ∈ Finset.range d', PowerSeries.coeff (d' + 1)
              (2 * ((k + 1 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ k * A *
                PowerSeries.X ^ ((k + 1) * (k + 1 + 1)))) =
            ∑ m ∈ Finset.Icc 1 d', PowerSeries.coeff (d' + 1)
              (2 * (m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m - 1) * A *
                PowerSeries.X ^ (m * (m + 1))) :=
          Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
            (fun _ _ _ _ h => Nat.succ.inj h)
            (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
              by have := (Finset.mem_Icc.mp hm).1; omega⟩)
            (fun k _ => by simp only [Nat.add_sub_cancel])
        rw [hbij]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ d')) fun m hm hnm => ?_
        have hmd : m = d' + 1 := by
          simp only [Finset.mem_Icc, not_and, not_le] at hm hnm; omega
        subst hmd
        rw [mul_comm _ (PowerSeries.X ^ _)]
        exact coeff_X_pow_mul_eq_zero _ (by nlinarith)
  · rcases d with _ | _ | d'
    · simp
    · simp only [Finset.sum_range_one, show ¬(2 ≤ 0) by omega, ↓reduceIte, map_zero,
        Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.reduceMul,
        mul_comm _ (PowerSeries.X ^ 3)]
      exact (coeff_X_pow_mul_eq_zero _ (by omega)).symm
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, map_zero, add_zero,
        show ∀ k : ℕ, 2 ≤ k + 1 + 1 from fun _ => by omega,
        show ∀ k : ℕ, k + 1 + 1 - 2 = k from fun _ => rfl,
        show ∀ k : ℕ, k + 1 + 1 - 1 = k + 1 from fun _ => rfl,
        show ∀ k : ℕ, k + 1 + 1 + 1 = k + 3 from fun _ => rfl]
      have hbij : (∑ k ∈ Finset.range d', PowerSeries.coeff (d' + 2)
            (4 * (Nat.choose (k + 1 + 1) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ k *
              A ^ 2 * PowerSeries.X ^ ((k + 1) * (k + 3)))) =
          ∑ m ∈ Finset.Icc 1 d', PowerSeries.coeff (d' + 2)
            (4 * (Nat.choose (m + 1) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m - 1) *
              A ^ 2 * PowerSeries.X ^ (m * (m + 2))) :=
        Finset.sum_bij (fun k _ => k + 1)
          (fun k hk => Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
          (fun _ _ _ _ h => Nat.succ.inj h)
          (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
            by have := (Finset.mem_Icc.mp hm).1; omega⟩)
          (fun k _ => by
            simp only [Nat.add_sub_cancel, show k + 1 + 2 = k + 3 from rfl])
      rw [hbij]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnm => ?_
      have hge : d' + 1 ≤ m := by
        simp only [Finset.mem_Icc, not_and, not_le] at hm hnm; omega
      rw [mul_comm _ (PowerSeries.X ^ _)]
      exact coeff_X_pow_mul_eq_zero _ (by nlinarith)

private lemma bilateral_mod8_neg (A : PowerSeries ℤ) (d : ℕ) :
    (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d (intBilateralTerm A (-(m : ℤ)))) ≡
    (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        ((-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2))) +
    (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (2 * ((m + 1 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A *
          PowerSeries.X ^ (m * (m + 1)))) +
    (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2)))) [ZMOD 8] := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.modEq_iff_dvd,
    ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hidx : (-(m : ℤ)) = Int.negSucc (m - 1) := by omega
  rw [hidx, ← Int.modEq_iff_dvd, ← map_add, ← map_add]
  have hnb := neg_branch_mod_eight A m hm1 d
  have hm1' : m - 1 + 1 = m := by omega
  have hm2' : m - 1 + 2 = m + 1 := by omega
  dsimp only [intBilateralTerm]
  rw [hm1', hm2']
  exact hnb

private lemma bilateral_mod8_s1 (d : ℕ) :
    PowerSeries.coeff d (-1 : PowerSeries ℤ) +
    ((∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        ((-1 : PowerSeries ℤ) ^ (m - 1) * PowerSeries.X ^ (m ^ 2))) +
     (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        ((-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2)))) =
    PowerSeries.coeff d (-theta4Series) := by
  rw [← Finset.sum_add_distrib, map_neg, map_neg, theta4Series, PowerSeries.coeff_mk]
  have hterm : ∀ m ∈ Finset.Icc 1 d,
      PowerSeries.coeff d ((-1 : PowerSeries ℤ) ^ (m - 1) * PowerSeries.X ^ (m ^ 2)) +
        PowerSeries.coeff d ((-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2)) =
      if m ^ 2 = d then -(2 * (-1 : ℤ) ^ m) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [neg_one_pow_pred_eq_succ m hm1, ← two_mul]
    have hc : (2 : ℤ) * PowerSeries.coeff d
        ((-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2)) =
        if m ^ 2 = d then 2 * (-1 : ℤ) ^ (m + 1) else 0 := by
      have hsm : (-1 : PowerSeries ℤ) ^ (m + 1) * PowerSeries.X ^ (m ^ 2) =
          PowerSeries.C ((-1 : ℤ) ^ (m + 1)) * PowerSeries.X ^ (m ^ 2) := by
        rw [map_pow, map_neg, map_one]
      rw [hsm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h : d = m ^ 2
      · subst h; simp
      · have h' : m ^ 2 ≠ d := Ne.symm h; simp [h, h']
    rw [hc, neg_one_int_pow_succ m]
    by_cases h : m ^ 2 = d <;> simp [h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · simp only [PowerSeries.coeff_one, if_neg hd0, neg_zero, zero_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : m ^ 2 = d <;> simp [h]

private lemma bilateral_mod8_s2 (A : PowerSeries ℤ) (d : ℕ) :
    PowerSeries.coeff d (-2 * A) +
    ((∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (2 * (m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m - 1) * A *
          PowerSeries.X ^ (m * (m + 1)))) +
     (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (2 * ((m + 1 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A *
          PowerSeries.X ^ (m * (m + 1))))) =
    PowerSeries.coeff d (-2 * A * stretchSeries 2 jacobiCube) := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ m ∈ Finset.Icc 1 d,
      PowerSeries.coeff d (2 * (m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m - 1) * A *
          PowerSeries.X ^ (m * (m + 1))) +
        PowerSeries.coeff d (2 * ((m + 1 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) *
          A * PowerSeries.X ^ (m * (m + 1))) =
      PowerSeries.coeff d ((-2 * A) *
        (PowerSeries.C ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) *
          PowerSeries.X ^ (m * (m + 1)))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [neg_one_pow_pred_eq_succ m hm1, ← map_add]
    congr 1
    rw [pow_succ (-1 : PowerSeries ℤ) m]
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl hterm,
    PowerSeries.coeff_mul d (-2 * A) (stretchSeries 2 jacobiCube),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrhs_jc : ∀ i ∈ Finset.range (d + 1),
      PowerSeries.coeff i (-2 * A) * PowerSeries.coeff (d - i) (stretchSeries 2 jacobiCube) =
        PowerSeries.coeff i (-2 * A) *
          ∑ m ∈ Finset.range (d - i + 1),
            if m * (m + 1) = d - i then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0 :=
    fun i _ => by rw [coeff_stretch_jacobiCube]
  rw [Finset.sum_congr rfl hrhs_jc]
  have hlhs : PowerSeries.coeff d (-2 * A) +
      (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d ((-2 * A) *
        (PowerSeries.C ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) * PowerSeries.X ^ (m * (m + 1))))) =
      ∑ m ∈ Finset.range (d + 1),
        PowerSeries.coeff d ((-2 * A) *
          (PowerSeries.C ((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)) *
            PowerSeries.X ^ (m * (m + 1)))) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d)]
    simp [ico_one_succ]
  rw [hlhs]
  trans ∑ i ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
      PowerSeries.coeff i (-2 * A) *
        (if m * (m + 1) = d - i then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : d - i = m * (m + 1)
    · simp [h]
    · have h' : m * (m + 1) ≠ d - i := Ne.symm h
      simp [h, h']
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_).symm
    simp only [Finset.mem_range, not_lt] at hm
    rw [if_neg (by nlinarith)]

private lemma bilateral_mod8_s3 (A : PowerSeries ℤ) (d : ℕ) :
    PowerSeries.coeff d (4 * A ^ 2) +
    ((∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (4 * (Nat.choose (m + 1) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m - 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2)))) +
     (∑ m ∈ Finset.Icc 1 d, PowerSeries.coeff d
        (4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (m + 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2))))) ≡
    PowerSeries.coeff d (4 * A ^ 2 * stretchSeries 8 gaussPsi) [ZMOD 8] := by
  rw [← Finset.sum_add_distrib]
  have hch_sq : ∀ m : ℕ, Nat.choose (m + 1) 2 + Nat.choose (m + 2) 2 = (m + 1) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_succ_succ' (k + 2) 1,
          Nat.choose_one_right, Nat.choose_one_right]
        linarith
  have hterm : ∀ m ∈ Finset.Icc 1 d,
      PowerSeries.coeff d (4 * (Nat.choose (m + 1) 2 : PowerSeries ℤ) *
          (-1 : PowerSeries ℤ) ^ (m - 1) * A ^ 2 * PowerSeries.X ^ (m * (m + 2))) +
        PowerSeries.coeff d (4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) *
          (-1 : PowerSeries ℤ) ^ (m + 1) * A ^ 2 * PowerSeries.X ^ (m * (m + 2))) ≡
      (if Even m then PowerSeries.coeff d (4 * A ^ 2 * PowerSeries.X ^ (m * (m + 2))) else 0)
        [ZMOD 8] := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [neg_one_pow_pred_eq_succ m hm1, ← map_add]
    have hsum : 4 * (Nat.choose (m + 1) 2 : PowerSeries ℤ) * (-1) ^ (m + 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2)) +
        4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) * (-1) ^ (m + 1) * A ^ 2 *
          PowerSeries.X ^ (m * (m + 2)) =
        PowerSeries.C (4 * (-1 : ℤ) ^ (m + 1) * ((m : ℤ) + 1) ^ 2) *
          (A ^ 2 * PowerSeries.X ^ (m * (m + 2))) := by
      have hcs : (Nat.choose (m + 1) 2 : PowerSeries ℤ) + (Nat.choose (m + 2) 2 : PowerSeries ℤ) =
          ((m : PowerSeries ℤ) + 1) ^ 2 := by
        have := congr_arg (fun t : ℕ => (t : PowerSeries ℤ)) (hch_sq m)
        simpa [Nat.cast_add, Nat.cast_pow] using this
      simp only [map_mul, map_pow, map_neg, map_one, map_add, map_ofNat, map_natCast]
      calc
        _ = 4 * ((Nat.choose (m + 1) 2 : PowerSeries ℤ) + (Nat.choose (m + 2) 2 : PowerSeries ℤ)) *
              (-1) ^ (m + 1) * A ^ 2 * PowerSeries.X ^ (m * (m + 2)) := by ring
        _ = _ := by rw [hcs]; ring
    rw [hsum, PowerSeries.coeff_C_mul]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [if_pos ⟨r, rfl⟩,
        show 4 * A ^ 2 * PowerSeries.X ^ ((r + r) * (r + r + 2)) =
          PowerSeries.C 4 * (A ^ 2 * PowerSeries.X ^ ((r + r) * (r + r + 2))) by
          rw [map_ofNat, mul_assoc],
        PowerSeries.coeff_C_mul, Int.modEq_iff_dvd]
      have hodd : (-1 : ℤ) ^ (r + r + 1) = -1 := Odd.neg_one_pow ⟨r, by ring⟩
      have h8 : (8 : ℤ) ∣ 4 - 4 * (-1) * ((r + r : ℕ) + 1 : ℤ) ^ 2 := by
        refine ⟨2 * (r : ℤ) ^ 2 + 2 * (r : ℤ) + 1, ?_⟩
        push_cast
        ring
      rw [hodd, ← sub_mul]
      exact dvd_mul_of_dvd_left (by simpa using h8) _
    · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨r, rfl⟩), Int.modEq_iff_dvd,
        zero_sub, dvd_neg]
      have h8 : (8 : ℤ) ∣ 4 * (-1 : ℤ) ^ (2 * r + 1 + 1) * (((2 * r + 1 : ℕ) : ℤ) + 1) ^ 2 := by
        have hev : (-1 : ℤ) ^ (2 * r + 1 + 1) = 1 := Even.neg_one_pow ⟨r + 1, by ring⟩
        rw [hev]
        refine ⟨2 * ((r : ℤ) + 1) ^ 2, ?_⟩
        push_cast
        ring
      exact dvd_mul_of_dvd_left h8 _
  have hsum_mod : (∑ m ∈ Finset.Icc 1 d,
      (PowerSeries.coeff d (4 * (Nat.choose (m + 1) 2 : PowerSeries ℤ) *
          (-1 : PowerSeries ℤ) ^ (m - 1) * A ^ 2 * PowerSeries.X ^ (m * (m + 2))) +
        PowerSeries.coeff d (4 * (Nat.choose (m + 2) 2 : PowerSeries ℤ) *
          (-1 : PowerSeries ℤ) ^ (m + 1) * A ^ 2 * PowerSeries.X ^ (m * (m + 2))))) ≡
      ∑ m ∈ Finset.Icc 1 d,
        (if Even m then PowerSeries.coeff d (4 * A ^ 2 * PowerSeries.X ^ (m * (m + 2))) else 0)
        [ZMOD 8] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun m hm => Int.modEq_iff_dvd.mp (hterm m hm)
  refine (hsum_mod.add_left _).trans (modEq_of_eq ?_)
  -- Reindex even m = 2*r (r ≥ 1): m*(m+2) = 4*r*(r+1), plus r = 0 gives 4*A^2.
  have hev_sum : PowerSeries.coeff d (4 * A ^ 2) +
      (∑ m ∈ Finset.Icc 1 d,
        if Even m then PowerSeries.coeff d (4 * A ^ 2 * PowerSeries.X ^ (m * (m + 2))) else 0) =
      ∑ r ∈ Finset.range (d + 1),
        PowerSeries.coeff d (4 * A ^ 2 * PowerSeries.X ^ (4 * (r * (r + 1)))) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d),
      ico_one_succ]
    simp only [Nat.zero_mul, Nat.mul_zero, pow_zero, mul_one]
    congr 1
    rw [← Finset.sum_filter]
    trans ∑ r ∈ Finset.Icc 1 (d / 2),
        PowerSeries.coeff d (4 * A ^ 2 * PowerSeries.X ^ (4 * (r * (r + 1))))
    · refine Finset.sum_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc, even_iff_two_dvd] at hm ⊢
        omega
      · intro a ha b hb h
        simp only [Finset.mem_filter, even_iff_two_dvd] at ha hb
        omega
      · intro r hr
        simp only [Finset.mem_Icc, Finset.mem_filter, even_iff_two_dvd] at hr ⊢
        exact ⟨2 * r, ⟨⟨by omega, by omega⟩, ⟨r, rfl⟩⟩, by omega⟩
      · intro m hm
        simp only [Finset.mem_filter, even_iff_two_dvd] at hm
        obtain ⟨r, rfl⟩ := hm.2
        rw [Nat.mul_div_cancel_left r (by omega),
          show 2 * r * (2 * r + 2) = 4 * (r * (r + 1)) by ring]
    · refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnr => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hr hnr
      have hdr : d / 2 + 1 ≤ r := hnr hr.1
      have hgt : d < 4 * (r * (r + 1)) := by
        have h1 : 2 * (d / 2 + 1) > d := by omega
        have h2 : r ≤ r * (r + 1) := Nat.le_mul_of_pos_right r (by omega)
        omega
      rw [mul_comm _ (PowerSeries.X ^ _)]
      exact coeff_X_pow_mul_eq_zero _ hgt
  rw [hev_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrhs_gp : (∑ i ∈ Finset.range (d + 1),
        PowerSeries.coeff i (4 * A ^ 2) * PowerSeries.coeff (d - i) (stretchSeries 8 gaussPsi)) =
      ∑ i ∈ Finset.range (d + 1),
        PowerSeries.coeff i (4 * A ^ 2) *
          ∑ r ∈ Finset.range (d - i + 1), if 4 * (r * (r + 1)) = d - i then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (8 : ℕ) = 2 * 4 from rfl, coeff_stretch_gaussPsi 4 (d - i) (by omega)]
  rw [hrhs_gp]
  trans ∑ i ∈ Finset.range (d + 1),
      PowerSeries.coeff i (4 * A ^ 2) *
        ∑ r ∈ Finset.range (d + 1), if 4 * (r * (r + 1)) = d - i then (1 : ℤ) else 0
  · have hexp_ev : ∀ r ∈ Finset.range (d + 1),
        PowerSeries.coeff d (4 * A ^ 2 * PowerSeries.X ^ (4 * (r * (r + 1)))) =
          ∑ i ∈ Finset.range (d + 1),
            PowerSeries.coeff i (4 * A ^ 2) *
              (if 4 * (r * (r + 1)) = d - i then (1 : ℤ) else 0) := by
      intro r _
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerSeries.coeff_X_pow]
      by_cases h : d - i = 4 * (r * (r + 1))
      · simp [h]
      · have h' : 4 * (r * (r + 1)) ≠ d - i := Ne.symm h
        simp [h, h']
    rw [Finset.sum_congr rfl hexp_ev, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_).symm
    simp only [Finset.mem_range, not_lt] at hr
    rw [if_neg (by nlinarith)]
-- Wait: combine hs1, hs2, hs3 using n0 = -1 - 2*A + 4*A^2 (mod 8).
-- Direct check of n0: (1 + 2(1-A) + 4(1-A)^2) = 7 - 10A + 4A^2 ≡ -1 - 2A + 4A^2 (mod 8)

private lemma bilateral_mod8_n0 (A : PowerSeries ℤ)
    (hA : PowerSeries.constantCoeff A = 1) (d : ℕ) :
    PowerSeries.coeff d (intBilateralTerm A 0) ≡
    PowerSeries.coeff d (-1 : PowerSeries ℤ) + PowerSeries.coeff d (-2 * A) +
      PowerSeries.coeff d (4 * A ^ 2) [ZMOD 8] := by
  let V : PowerSeries ℤ := 1 - A
  have hV : PowerSeries.constantCoeff V = 0 := by simp [V, hA]
  have h2A : 2 * A - 1 = 1 - 2 * V := by simp [V]; ring
  have hinv : PowerSeries.coeff d (intBilateralTerm A 0) ≡
      PowerSeries.coeff d (1 + 2 * V + 4 * V ^ 2) [ZMOD 8] := by
    dsimp only [intBilateralTerm]
    rw [h2A]
    exact inv_one_sub_two_mod_eight V hV d
  refine hinv.trans ?_
  simp only [← map_add, Int.modEq_iff_dvd, ← map_sub]
  have halg : (-1 + -2 * A + 4 * A ^ 2) - (1 + 2 * V + 4 * V ^ 2) =
      PowerSeries.C 8 * (A - 1) := by
    rw [show PowerSeries.C (8 : ℤ) = 8 by simp]
    simp only [V]
    ring
  rw [halg, PowerSeries.coeff_C_mul]
  exact dvd_mul_right 8 _

/-- Unconditional modulo-8 bilateral collapse: for every `A ∈ ℤ[[x]]` with `A(0) = 1`, the formal
bilateral sum `S(x) = ∑_{n ∈ ℤ} x^n * (2 * A(x) - x^n)^(n - 1)` lies in `ℤ[[x]]` and satisfies
`S(x) ≡ -θ_4(x) - 2 * A(x) * J(x^2) + 4 * A(x)^2 * ψ(x^8) (mod 8)` coefficient-wise. -/
theorem bilateral_mod_eight (A : PowerSeries ℤ) (hA : PowerSeries.constantCoeff A = 1) :
    ∃ S : PowerSeries ℤ, SatisfiesBilateralEq S A ∧
      ∀ d : ℕ, PowerSeries.coeff d S ≡
        PowerSeries.coeff d
          (-theta4Series - 2 * A * stretchSeries 2 jacobiCube +
            4 * A ^ 2 * stretchSeries 8 gaussPsi) [ZMOD 8] := by
  refine ⟨intBilateralSeries A, intBilateralSeries_hasSum A hA, ?_⟩
  intro d
  rw [intBilateralSeries, PowerSeries.coeff_mk]
  have hsplit : Finset.Icc (-(d : ℤ)) (d : ℤ) =
      insert (0 : ℤ) ((Finset.range d).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) ∪
        (Finset.Icc 1 d).image (fun m : ℕ => -(m : ℤ))) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · intro hn
      by_cases h0 : n = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        by_cases hp : 0 < n
        · exact Or.inl ⟨(n - 1).toNat, by omega, by omega⟩
        · exact Or.inr ⟨(-n).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
  have h0not : (0 : ℤ) ∉ (Finset.range d).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) ∪
      (Finset.Icc 1 d).image (fun m : ℕ => -(m : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc, not_or,
      not_exists]
    exact ⟨fun k _ => by omega, fun m _ => by omega⟩
  have hdisj : Disjoint ((Finset.range d).image (fun k : ℕ => ((k + 1 : ℕ) : ℤ)))
      ((Finset.Icc 1 d).image (fun m : ℕ => -(m : ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    rintro _ ⟨k, _, rfl⟩ ⟨m, _, heq⟩
    omega
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_injective h))]
  have hpos := bilateral_mod8_pos A d
  have hneg := bilateral_mod8_neg A d
  have hs1 := bilateral_mod8_s1 d
  have hs2 := bilateral_mod8_s2 A d
  have hs3 := bilateral_mod8_s3 A d
  have hn0' := bilateral_mod8_n0 A hA d
  have hring : ∀ a0 b0 c0 a1 b1 c1 a2 b2 c2 : ℤ,
      (a0 + b0 + c0) + ((a1 + b1 + c1) + (a2 + b2 + c2)) =
        (a0 + (a1 + a2)) + (b0 + (b1 + b2)) + (c0 + (c1 + c2)) := by intros; ring
  have hrearr := (hn0'.add (hpos.add hneg)).trans
    (modEq_of_eq (hring _ _ _ _ _ _ _ _ _))
  rw [hs1, hs2] at hrearr
  refine hrearr.trans ?_
  have hfinal := hs3.add_left (PowerSeries.coeff d (-theta4Series) +
    PowerSeries.coeff d (-2 * A * stretchSeries 2 jacobiCube))
  simpa [map_add, map_sub, sub_eq_add_neg, neg_mul] using hfinal

private lemma intBilateralSeries_coeff_even (A : PowerSeries ℤ)
    (hA : PowerSeries.constantCoeff A = 1) {d : ℕ} (hd : 1 ≤ d) :
    2 ∣ PowerSeries.coeff d (intBilateralSeries A) := by
  obtain ⟨S, hS, hmod⟩ := bilateral_mod_eight A hA
  have hSeq : S = intBilateralSeries A :=
    (toLaurentQ_eq_iff _ _).mp (hasFormalBilateralSum_unique hS (intBilateralSeries_hasSum A hA))
  rw [← hSeq]
  have h2 := Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 8) (hmod d)
  have hrhs : (2 : ℤ) ∣ PowerSeries.coeff d
      (-theta4Series - 2 * A * stretchSeries 2 jacobiCube +
        4 * A ^ 2 * stretchSeries 8 gaussPsi) := by
    have ht : (2 : ℤ) ∣ PowerSeries.coeff d (-theta4Series) := by
      have hd0 : d ≠ 0 := by omega
      simp only [map_neg, theta4Series, PowerSeries.coeff_mk, if_neg hd0, dvd_neg]
      refine Finset.dvd_sum fun k _ => ?_
      by_cases h : k ^ 2 = d <;> simp [h]
    have h2m : (2 : ℤ) ∣ PowerSeries.coeff d (2 * A * stretchSeries 2 jacobiCube) := by
      rw [mul_assoc, show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]
      exact dvd_mul_right 2 _
    have h4m : (2 : ℤ) ∣ PowerSeries.coeff d (4 * A ^ 2 * stretchSeries 8 gaussPsi) := by
      rw [mul_assoc, show (4 : PowerSeries ℤ) = PowerSeries.C 4 by simp, PowerSeries.coeff_C_mul]
      exact dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (dvd_mul_right 4 _)
    simp only [map_add, map_sub]
    exact dvd_add (dvd_sub ht h2m) h4m
  rw [Int.modEq_iff_dvd] at h2
  have := dvd_sub hrhs h2
  simpa using this

private lemma coeff_eq_of_trunc {P Q : PowerSeries ℤ} {d : ℕ}
    (h : ∀ i : ℕ, i < d → PowerSeries.coeff i P = PowerSeries.coeff i Q) :
    ∀ k : ℕ, ∀ i : ℕ, i < d → PowerSeries.coeff i (P ^ k) = PowerSeries.coeff i (Q ^ k)
  | 0, i, _ => rfl
  | k + 1, i, hi => by
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_eq_of_trunc h k p.1 (by omega), h p.2 (by omega)]

private lemma coeff_invOfUnit_congr {P Q : PowerSeries ℤ} {d : ℕ}
    (h : ∀ i : ℕ, i ≤ d → PowerSeries.coeff i P = PowerSeries.coeff i Q) :
    ∀ i : ℕ, i ≤ d →
      PowerSeries.coeff i (PowerSeries.invOfUnit P 1) =
        PowerSeries.coeff i (PowerSeries.invOfUnit Q 1) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h j ih =>
      rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit]
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte]
      · rw [if_neg hj0, if_neg hj0]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpa := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        split_ifs with hlt
        · rw [ih p.2 hlt (by omega), h p.1 (by omega)]
        · rfl

private lemma intBilateralSeries_shift_top {A B : PowerSeries ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hA : PowerSeries.constantCoeff A = 1)
    (hlow : ∀ i : ℕ, i < d → PowerSeries.coeff i A = PowerSeries.coeff i B) :
    PowerSeries.coeff d (intBilateralSeries B) =
      PowerSeries.coeff d (intBilateralSeries A) -
        2 * (PowerSeries.coeff d B - PowerSeries.coeff d A) := by
  have hB : PowerSeries.constantCoeff B = 1 := by
    have h0 : PowerSeries.coeff 0 B = 1 := by
      rw [← hlow 0 hd, PowerSeries.coeff_zero_eq_constantCoeff]; exact hA
    rwa [PowerSeries.coeff_zero_eq_constantCoeff] at h0
  rw [intBilateralSeries, intBilateralSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have h0in : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := by simp
  rw [← Finset.add_sum_erase _ _ h0in, ← Finset.add_sum_erase _ _ h0in]
  have hrest : ∀ n ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
      PowerSeries.coeff d (intBilateralTerm B n) = PowerSeries.coeff d (intBilateralTerm A n) := by
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    cases n with
    | ofNat m =>
        cases m with
        | zero => exact absurd rfl hn0
        | succ k =>
            simp only [intBilateralTerm, PowerSeries.coeff_X_pow_mul']
            by_cases hle : k + 1 ≤ d
            · rw [if_pos hle, if_pos hle]
              refine coeff_eq_of_trunc (d := d) ?_ k (d - (k + 1)) (by omega)
              intro i hi
              simp [map_sub, coeff_two_mul_int, hlow i hi]
            · simp [hle]
    | negSucc k =>
        simp only [intBilateralTerm]
        rw [show (-1 : PowerSeries ℤ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
              PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ (k + 1) * B) 1 ^ (k + 2) =
            PowerSeries.C ((-1 : ℤ) ^ (k + 2)) * (PowerSeries.X ^ ((k + 1) ^ 2) *
              PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ (k + 1) * B) 1 ^ (k + 2)) by
            rw [map_pow, map_neg, map_one]; ring,
          show (-1 : PowerSeries ℤ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
              PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ (k + 1) * A) 1 ^ (k + 2) =
            PowerSeries.C ((-1 : ℤ) ^ (k + 2)) * (PowerSeries.X ^ ((k + 1) ^ 2) *
              PowerSeries.invOfUnit (1 - 2 * PowerSeries.X ^ (k + 1) * A) 1 ^ (k + 2)) by
            rw [map_pow, map_neg, map_one]; ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
        by_cases hle : (k + 1) ^ 2 ≤ d
        · rw [if_pos hle, if_pos hle]
          congr 1
          have hlt : d - (k + 1) ^ 2 < d := by
            have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
            omega
          refine coeff_eq_of_trunc (d := d) ?_ (k + 2) (d - (k + 1) ^ 2) hlt
          intro i hi
          refine coeff_invOfUnit_congr (d := d) ?_ i (by omega)
          intro j hj
          simp only [map_sub, mul_assoc,
            show (2 : PowerSeries ℤ) * (PowerSeries.X ^ (k + 1) * B) =
              PowerSeries.C 2 * (PowerSeries.X ^ (k + 1) * B) from rfl,
            show (2 : PowerSeries ℤ) * (PowerSeries.X ^ (k + 1) * A) =
              PowerSeries.C 2 * (PowerSeries.X ^ (k + 1) * A) from rfl,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
          by_cases hkj : k + 1 ≤ j
          · simp [hkj, hlow (j - (k + 1)) (by omega)]
          · simp [hkj]
        · simp [hle]
  rw [Finset.sum_congr rfl hrest]
  suffices hn0 : PowerSeries.coeff d (intBilateralTerm B 0) =
      PowerSeries.coeff d (intBilateralTerm A 0) -
        2 * (PowerSeries.coeff d B - PowerSeries.coeff d A) by linarith
  have hd0 : d ≠ 0 := by omega
  dsimp only [intBilateralTerm]
  have hinv_low : ∀ i : ℕ, i < d →
      PowerSeries.coeff i (PowerSeries.invOfUnit (2 * B - 1) 1) =
        PowerSeries.coeff i (PowerSeries.invOfUnit (2 * A - 1) 1) := by
    intro i hi
    refine coeff_invOfUnit_congr (d := d - 1) ?_ i (by omega)
    intro j hj
    simp [map_sub, coeff_two_mul_int, hlow j (by omega)]
  rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit, if_neg hd0, if_neg hd0]
  simp only [Units.val_one, inv_one, ← Finset.sum_filter]
  have h0mem : ((d, 0) : ℕ × ℕ) ∈
      (Finset.HasAntidiagonal.antidiagonal d).filter (fun x => x.2 < d) :=
    Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d), hd⟩
  rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
  have herase : ∀ p ∈
      ((Finset.HasAntidiagonal.antidiagonal d).filter (fun x => x.2 < d)).erase (d, 0),
      PowerSeries.coeff p.1 (2 * B - 1) *
          PowerSeries.coeff p.2 (PowerSeries.invOfUnit (2 * B - 1) 1) =
        PowerSeries.coeff p.1 (2 * A - 1) *
          PowerSeries.coeff p.2 (PowerSeries.invOfUnit (2 * A - 1) 1) := by
    intro p hp
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp1 : p.1 < d := by
      rcases p with ⟨p1, p2⟩
      by_cases hp2 : p2 = 0
      · exfalso; apply hp.1; ext <;> simp_all
      · omega
    rw [hinv_low p.2 hp.2.2]
    congr 1
    simp [map_sub, coeff_two_mul_int, hlow p.1 hp1]
  rw [Finset.sum_congr rfl herase]
  have hc0B : PowerSeries.coeff 0 (PowerSeries.invOfUnit (2 * B - 1) 1) = 1 := by
    simp [PowerSeries.coeff_invOfUnit]
  have hc0A : PowerSeries.coeff 0 (PowerSeries.invOfUnit (2 * A - 1) 1) = 1 := by
    simp [PowerSeries.coeff_invOfUnit]
  have hcd : ∀ P : PowerSeries ℤ, PowerSeries.coeff d (2 * P - 1) = 2 * PowerSeries.coeff d P := by
    intro P
    simp [map_sub, PowerSeries.coeff_one, hd0,
      show (2 : PowerSeries ℤ) * P = PowerSeries.C 2 * P from rfl]
  rw [hc0B, hc0A, hcd B, hcd A]
  ring

private noncomputable def solveSeq (F : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 1
  | d + 1 =>
      let Aprev : PowerSeries ℤ :=
        PowerSeries.mk fun i => if i < d + 1 then solveSeq F i else 0
      (PowerSeries.coeff (d + 1) (intBilateralSeries Aprev) - PowerSeries.coeff (d + 1) F) / 2
termination_by d => d

/-- Exact solvability and uniqueness criterion for the general bilateral equation
`F(x) = ∑_{n ∈ ℤ} x^n * (2 * A(x) - x^n)^(n - 1)` in `1 + x * ℤ[[x]]`: a solution `A ∈ ℤ[[x]]` with
`A(0) = 1` exists (equivalently, `F(0) = 1` and a solution `A ∈ ℤ[[x]]` exists) if and only if
`F ∈ 1 + 2 * x * ℤ[[x]]`, and whenever `F ∈ 1 + 2 * x * ℤ[[x]]` the solution `A ∈ ℤ[[x]]` is unique
and satisfies `A(0) = 1`. -/
theorem existsUnique_bilateral_solution_iff (F : PowerSeries ℤ) :
    ((∃ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 1 ∧ SatisfiesBilateralEq F A) ↔
      PowerSeries.constantCoeff F = 1 ∧ ∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d F) ∧
    (PowerSeries.constantCoeff F = 1 → (∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d F) →
      ∃! A : PowerSeries ℤ, SatisfiesBilateralEq F A) := by
  have hex : PowerSeries.constantCoeff F = 1 → (∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d F) →
      ∃! A : PowerSeries ℤ, SatisfiesBilateralEq F A := by
    intro hF0 hFeven
    let A : PowerSeries ℤ := PowerSeries.mk (solveSeq F)
    have hA0 : PowerSeries.constantCoeff A = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [A, solveSeq]
    have hsol : intBilateralSeries A = F := by
      ext d
      cases d with
      | zero =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0]
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]
          simp [intBilateralSeries, intBilateralTerm]
      | succ k =>
          let Aprev : PowerSeries ℤ :=
            PowerSeries.mk fun i => if i < k + 1 then solveSeq F i else 0
          have hAp0 : PowerSeries.constantCoeff Aprev = 1 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff]
            simp [Aprev, solveSeq]
          have hlow : ∀ i : ℕ, i < k + 1 → PowerSeries.coeff i Aprev = PowerSeries.coeff i A := by
            intro i hi
            rw [PowerSeries.coeff_mk, if_pos hi, PowerSeries.coeff_mk]
          rw [intBilateralSeries_shift_top (Nat.succ_pos k) hAp0 hlow]
          have hApd : PowerSeries.coeff (k + 1) Aprev = 0 := by simp [Aprev]
          have hAd : PowerSeries.coeff (k + 1) A =
              (PowerSeries.coeff (k + 1) (intBilateralSeries Aprev) -
                PowerSeries.coeff (k + 1) F) / 2 := by
            rw [PowerSeries.coeff_mk]
            exact solveSeq.eq_2 F k
          have hdvd : (2 : ℤ) ∣ PowerSeries.coeff (k + 1) (intBilateralSeries Aprev) -
              PowerSeries.coeff (k + 1) F :=
            dvd_sub (intBilateralSeries_coeff_even Aprev hAp0 (Nat.succ_pos k))
              (hFeven (k + 1) (Nat.succ_pos k))
          rw [hApd, hAd, sub_zero, Int.mul_ediv_cancel' hdvd]
          ring
    refine ⟨A, (satisfiesBilateralEq_iff_eq hF0).mpr ⟨hA0, hsol⟩, ?_⟩
    intro B hB
    obtain ⟨hB0, hBsol⟩ := (satisfiesBilateralEq_iff_eq hF0).mp hB
    ext d
    induction d using Nat.strong_induction_on with
    | h m ih =>
        cases m with
        | zero =>
            simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hB0.trans hA0.symm
        | succ k =>
            have hlow : ∀ i : ℕ, i < k + 1 → PowerSeries.coeff i A = PowerSeries.coeff i B :=
              fun i hi => (ih i hi).symm
            have hsh := intBilateralSeries_shift_top (Nat.succ_pos k) hA0 hlow
            rw [hsol, hBsol] at hsh
            linarith
  refine ⟨⟨?_, fun ⟨h0, hev⟩ => ?_⟩, hex⟩
  · rintro ⟨A, hA0, hA⟩
    have hFeq : intBilateralSeries A = F :=
      (toLaurentQ_eq_iff _ _).mp (hasFormalBilateralSum_unique (intBilateralSeries_hasSum A hA0) hA)
    rw [← hFeq]
    refine ⟨?_, fun d hd => intBilateralSeries_coeff_even A hA0 hd⟩
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [intBilateralSeries, intBilateralTerm]
  · obtain ⟨A, hA, _⟩ := hex h0 hev
    exact ⟨A, constantCoeff_eq_one_of_satisfies h0 hA, hA⟩

private lemma theta4_even_coeffs :
    PowerSeries.constantCoeff theta4Series = 1 ∧
      ∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d theta4Series := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [theta4Series], fun d hd => ?_⟩
  have hd0 : d ≠ 0 := by omega
  simp only [theta4Series, PowerSeries.coeff_mk, if_neg hd0]
  exact Finset.dvd_sum fun k _ => by by_cases h : k ^ 2 = d <;> simp [h]

private lemma theta3_even_coeffs :
    PowerSeries.constantCoeff theta3Series = 1 ∧
      ∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d theta3Series := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [theta3Series], fun d hd => ?_⟩
  have hd0 : d ≠ 0 := by omega
  simp only [theta3Series, PowerSeries.coeff_mk, if_neg hd0]
  exact Finset.dvd_sum fun k _ => by by_cases h : k ^ 2 = d <;> simp [h]

private lemma frobenius_mod_two (P : PowerSeries ℤ) :
    SeriesModEq 2 (P ^ 2) (stretchSeries 2 P) := by
  intro d
  rw [sq, PowerSeries.coeff_mul, stretchSeries, PowerSeries.coeff_mk, Int.modEq_iff_dvd]
  by_cases h2 : 2 ∣ d
  · obtain ⟨k, rfl⟩ := h2
    rw [if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k (by omega)]
    have hkmem : ((k, k) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (2 * k) := by simp [two_mul]
    rw [← Finset.add_sum_erase _ _ hkmem]
    have hpair : (2 : ℤ) ∣ ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * k)).erase (k, k),
        PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 P := by
      let S := (Finset.HasAntidiagonal.antidiagonal (2 * k)).erase (k, k)
      have hsplit : S = S.filter (fun p => p.1 < p.2) ∪ S.filter (fun p => p.2 < p.1) := by
        ext ⟨a, b⟩
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, ne_eq,
          Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk.injEq]
        omega
      have hdisj : Disjoint (S.filter (fun p => p.1 < p.2)) (S.filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp at h1 h2
        omega
      change (2 : ℤ) ∣ ∑ p ∈ S, PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 P
      rw [hsplit, Finset.sum_union hdisj]
      have hswap : (∑ p ∈ S.filter (fun p => p.2 < p.1),
          PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 P) =
          ∑ p ∈ S.filter (fun p => p.1 < p.2),
            PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 P :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun ⟨a, b⟩ hp => by simp [S] at hp ⊢; omega)
          (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by simp at h; ext <;> simp [h])
          (fun ⟨a, b⟩ hp => ⟨(b, a), by simp [S] at hp ⊢; omega, rfl⟩)
          (fun p _ => mul_comm _ _)
      rw [hswap, ← two_mul]
      exact dvd_mul_right 2 _
    have hdiag : (2 : ℤ) ∣ PowerSeries.coeff k P * PowerSeries.coeff k P -
        PowerSeries.coeff k P := by
      set c := PowerSeries.coeff k P
      rcases Int.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨2 * r ^ 2 - r, by rw [hr]; ring⟩
      · exact ⟨2 * r ^ 2 + r, by rw [hr]; ring⟩
    have hre : ∀ x y z : ℤ, z - (x + y) = -(x - z) - y := by intros; ring
    dsimp only
    rw [hre]
    exact dvd_sub hdiag.neg_right hpair
  · rw [if_neg h2, zero_sub, dvd_neg]
    let S := Finset.HasAntidiagonal.antidiagonal d
    have hsplit : S = S.filter (fun p => p.1 < p.2) ∪ S.filter (fun p => p.2 < p.1) := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · intro hab
        have hne : a ≠ b := fun heq => h2 ⟨a, by omega⟩
        omega
      · omega
    have hdisj : Disjoint (S.filter (fun p => p.1 < p.2)) (S.filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2; simp at h1 h2; omega
    change (2 : ℤ) ∣ ∑ p ∈ S, _
    rw [hsplit, Finset.sum_union hdisj]
    have hswap : (∑ p ∈ S.filter (fun p => p.2 < p.1),
        PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 P) =
        ∑ p ∈ S.filter (fun p => p.1 < p.2),
          PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 P :=
      Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun ⟨a, b⟩ hp => by simp [S] at hp ⊢; omega)
        (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by simp at h; ext <;> simp [h])
        (fun ⟨a, b⟩ hp => ⟨(b, a), by simp [S] at hp ⊢; omega, rfl⟩)
        (fun p _ => mul_comm _ _)
    rw [hswap, ← two_mul]
    exact dvd_mul_right 2 _

private lemma stretchSeries_mul (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (P : PowerSeries ℤ) :
    stretchSeries s (stretchSeries t P) = stretchSeries (t * s) P := by
  ext d
  simp only [stretchSeries, PowerSeries.coeff_mk]
  by_cases h1 : s ∣ d
  · obtain ⟨q, rfl⟩ := h1
    rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q (by omega)]
    by_cases h2 : t ∣ q
    · obtain ⟨r, rfl⟩ := h2
      rw [if_pos ⟨r, rfl⟩, if_pos ⟨r, by ring⟩, Nat.mul_div_cancel_left r (by omega),
        show s * (t * r) = (t * s) * r by ring,
        Nat.mul_div_cancel_left r (Nat.mul_pos ht hs)]
    · rw [if_neg h2, if_neg]
      rintro ⟨r, hr⟩
      exact h2 ⟨r, mul_left_cancel₀ (by omega : s ≠ 0) (by linarith)⟩
  · rw [if_neg h1, if_neg]
    rintro ⟨r, hr⟩
    exact h1 ⟨t * r, by linarith⟩

private lemma jacobiCube_mod_two :
    SeriesModEq 2 (stretchSeries 2 jacobiCube) (stretchSeries 2 gaussPsi) := by
  intro d
  rw [coeff_stretch_jacobiCube, show (2 : ℕ) = 2 * 1 from rfl,
    coeff_stretch_gaussPsi 1 d (by omega), Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ => ?_
  simp only [one_mul]
  by_cases h : m * (m + 1) = d
  · rw [if_pos h, if_pos h]
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow, one_mul]
      exact ⟨-(m : ℤ), by ring⟩
    · rw [hm.neg_one_pow]
      exact ⟨(m : ℤ) + 1, by ring⟩
  · simp [h]

private lemma deformation_master_congruences (H A : PowerSeries ℤ)
    (hH : PowerSeries.constantCoeff H = 0)
    (hsol : SatisfiesBilateralEq (theta4Series + 4 * H) A) :
    SeriesModEq 2 (A * stretchSeries 2 gaussPsi) 1 ∧
      SeriesModEq 4 (A * stretchSeries 2 jacobiCube) (modFourRemainder + 2 * H) := by
  have hF0 : PowerSeries.constantCoeff (theta4Series + 4 * H) = 1 := by
    simp [theta4_even_coeffs.1, hH]
  have hA0 : PowerSeries.constantCoeff A = 1 := constantCoeff_eq_one_of_satisfies hF0 hsol
  obtain ⟨S, hS, hmod8⟩ := bilateral_mod_eight A hA0
  have hSeq : S = theta4Series + 4 * H :=
    (toLaurentQ_eq_iff _ _).mp (hasFormalBilateralSum_unique hS hsol)
  rw [hSeq] at hmod8
  -- Rearrange mod 8: 2 * (A * J(x^2)) ≡ -2 * θ_4(x) - 4 * H(x) + 4 * A^2 * ψ(x^8) (mod 8)
  -- Divide by 2: A * J(x^2) ≡ -θ_4(x) - 2 * H(x) + 2 * A^2 * ψ(x^8) (mod 4)
  have hmod4_raw : SeriesModEq 4 (A * stretchSeries 2 jacobiCube)
      (-theta4Series + 2 * H + 2 * (A ^ 2 * stretchSeries 8 gaussPsi)) := by
    intro d
    have h8 := hmod8 d
    rw [Int.modEq_iff_dvd] at h8 ⊢
    obtain ⟨t, ht⟩ := h8
    have h2 : 2 * (PowerSeries.coeff d (-theta4Series + 2 * H +
          2 * (A ^ 2 * stretchSeries 8 gaussPsi)) -
        PowerSeries.coeff d (A * stretchSeries 2 jacobiCube)) =
        8 * (PowerSeries.coeff d H + t) := by
      simp only [map_add, map_sub, map_neg, mul_assoc, coeff_two_mul_int,
        coeff_four_mul_int] at ht ⊢
      linarith
    exact ⟨PowerSeries.coeff d H + t, by linarith⟩
  -- Deduce mod 2 first: A * ψ(x^2) ≡ 1 (mod 2)
  have hmod2 : SeriesModEq 2 (A * stretchSeries 2 gaussPsi) 1 := by
    have h2a := seriesModEq_of_dvd (by norm_num : (2 : ℤ) ∣ 4) hmod4_raw
    have h2b := seriesModEq_mul (seriesModEq_refl 2 A) (seriesModEq_symm jacobiCube_mod_two)
    refine seriesModEq_trans (seriesModEq_trans h2b h2a) ?_
    intro d
    rw [Int.modEq_iff_dvd]
    have h2H : (2 : ℤ) ∣ PowerSeries.coeff d (2 * H) := by
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]
      exact dvd_mul_right 2 _
    have h2P : (2 : ℤ) ∣ PowerSeries.coeff d (2 * (A ^ 2 * stretchSeries 8 gaussPsi)) := by
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]
      exact dvd_mul_right 2 _
    have hth : (2 : ℤ) ∣ PowerSeries.coeff d 1 - PowerSeries.coeff d (-theta4Series) := by
      by_cases hd0 : d = 0
      · subst hd0
        exact ⟨1, by simp [theta4Series]⟩
      · simp only [PowerSeries.coeff_one, if_neg hd0, zero_sub, map_neg, neg_neg]
        exact theta4_even_coeffs.2 d (Nat.pos_of_ne_zero hd0)
    simp only [map_add]
    rw [show PowerSeries.coeff d 1 -
          (PowerSeries.coeff d (-theta4Series) + PowerSeries.coeff d (2 * H) +
            PowerSeries.coeff d (2 * (A ^ 2 * stretchSeries 8 gaussPsi))) =
        (PowerSeries.coeff d 1 - PowerSeries.coeff d (-theta4Series)) -
          PowerSeries.coeff d (2 * H) -
          PowerSeries.coeff d (2 * (A ^ 2 * stretchSeries 8 gaussPsi)) by ring]
    exact dvd_sub (dvd_sub hth h2H) h2P
  refine ⟨hmod2, ?_⟩
  -- Use Frobenius: A^2 * ψ(x^4) ≡ (A * ψ(x^2))^2 ≡ 1 (mod 2), and ψ(x^8) ≡ ψ(x^4)^2 (mod 2),
  -- so A^2 * ψ(x^8) ≡ (A^2 * ψ(x^4)) * ψ(x^4) ≡ ψ(x^4) (mod 2).
  have hpsi4 : SeriesModEq 2 (A ^ 2 * stretchSeries 8 gaussPsi) (stretchSeries 4 gaussPsi) := by
    have h8eq : stretchSeries 8 gaussPsi = stretchSeries 2 (stretchSeries 4 gaussPsi) := by
      rw [stretchSeries_mul 2 4 (by omega) (by omega)]
    have h4eq : stretchSeries 4 gaussPsi = stretchSeries 2 (stretchSeries 2 gaussPsi) := by
      rw [stretchSeries_mul 2 2 (by omega) (by omega)]
    have hfrob8 : SeriesModEq 2 (stretchSeries 8 gaussPsi) (stretchSeries 4 gaussPsi ^ 2) := by
      rw [h8eq]
      exact seriesModEq_symm (frobenius_mod_two (stretchSeries 4 gaussPsi))
    have hfrob4 : SeriesModEq 2 (stretchSeries 4 gaussPsi) (stretchSeries 2 gaussPsi ^ 2) := by
      rw [h4eq]
      exact seriesModEq_symm (frobenius_mod_two (stretchSeries 2 gaussPsi))
    have hApsi4 : SeriesModEq 2 (A ^ 2 * stretchSeries 4 gaussPsi) 1 := by
      refine seriesModEq_trans
        (seriesModEq_mul (seriesModEq_refl 2 (A ^ 2)) hfrob4) ?_
      rw [← mul_pow]
      simpa using seriesModEq_pow hmod2 2
    refine seriesModEq_trans
      (seriesModEq_mul (seriesModEq_refl 2 (A ^ 2)) hfrob8) ?_
    rw [show A ^ 2 * stretchSeries 4 gaussPsi ^ 2 =
      (A ^ 2 * stretchSeries 4 gaussPsi) * stretchSeries 4 gaussPsi by ring]
    simpa using seriesModEq_mul hApsi4 (seriesModEq_refl 2 (stretchSeries 4 gaussPsi))
  have h2psi4 : SeriesModEq 4 (2 * (A ^ 2 * stretchSeries 8 gaussPsi))
      (2 * stretchSeries 4 gaussPsi) := by
    simpa using seriesModEq_const_mul 2 hpsi4
  refine seriesModEq_trans hmod4_raw ?_
  have hstep := seriesModEq_add (seriesModEq_refl 4 (-theta4Series + 2 * H)) h2psi4
  refine seriesModEq_trans hstep ?_
  -- Finally: -theta4Series + 2 * ψ(x^4) ≡ modFourRemainder (mod 4).
  intro d
  simp only [map_add, modFourRemainder]
  have hsub : PowerSeries.coeff d (-theta4Series) +
      PowerSeries.coeff d (2 * stretchSeries 4 gaussPsi) ≡
      PowerSeries.coeff d (1 +
        2 * PowerSeries.mk (fun d => ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then (1 : ℤ) else 0) +
        2 * PowerSeries.mk
          (fun d => ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0))
      [ZMOD 4] := by
    have hc2 : ∀ P : PowerSeries ℤ, PowerSeries.coeff d (2 * P) = 2 * PowerSeries.coeff d P := by
      intro P
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul]
    simp only [map_add, map_neg, hc2, PowerSeries.coeff_mk,
      show (4 : ℕ) = 2 * 2 from rfl, coeff_stretch_gaussPsi 2 d (by omega), theta4Series]
    by_cases hd0 : d = 0
    · subst hd0
      simp [Int.ModEq]
    · simp only [if_neg hd0, PowerSeries.coeff_one, zero_add]
      have hpsi_split : (∑ m ∈ Finset.range (d + 1), if 2 * (m * (m + 1)) = d then (1 : ℤ) else 0) =
          ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0 := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos d),
          ico_one_succ, if_neg (by omega), zero_add]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc]
      rw [hpsi_split, Int.modEq_iff_dvd]
      have hcancel : (2 * ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then (1 : ℤ) else 0) +
            (2 * ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0) -
          (-(∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 * (-1 : ℤ) ^ k else 0) +
            2 * ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0) =
          ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 * (1 + (-1 : ℤ) ^ k) else 0 := by
        have : (2 * ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then (1 : ℤ) else 0) +
            (∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 * (-1 : ℤ) ^ k else 0) =
            ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 * (1 + (-1 : ℤ) ^ k) else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases h : k ^ 2 = d <;> simp [h, mul_add]
        linarith
      rw [hcancel]
      refine Finset.dvd_sum fun k _ => ?_
      by_cases h : k ^ 2 = d
      · rw [if_pos h]
        rcases Nat.even_or_odd k with hk | hk
        · simp [hk.neg_one_pow]
        · simp [hk.neg_one_pow]
      · simp [h]
  simpa [add_assoc, add_comm, add_left_comm] using hsub.add_right (PowerSeries.coeff d (2 * H))

/-- Master modulo-2 and modulo-4 congruences for the OEIS A363574 series `A(x)`:
`A(x) * ψ(x^2) ≡ 1 (mod 2)` and
`A(x) * J(x^2) ≡ 1 + 2 * ∑_{k ≥ 1} x^(k^2) + 2 * ∑_{m ≥ 1} x^(2*m*(m + 1)) (mod 4)`. -/
theorem master_congruences_mod_two_and_four (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    (∀ d : ℕ, PowerSeries.coeff d (A * stretchSeries 2 gaussPsi) ≡
      PowerSeries.coeff d 1 [ZMOD 2]) ∧
    (∀ d : ℕ, PowerSeries.coeff d (A * stretchSeries 2 jacobiCube) ≡
      PowerSeries.coeff d modFourRemainder [ZMOD 4]) := by
  have hsol : SatisfiesBilateralEq (theta4Series + 4 * 0) A := by
    simpa using (satisfiesTheta4Eq_iff A).mp hA
  have h := deformation_master_congruences 0 A (map_zero _) hsol
  exact ⟨h.1, fun d => by simpa using h.2 d⟩

/-! ## Section 4: Self-contained proofs of Jacobi cube, Gauss psi, and Jacobi theta_4 products -/

private noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => qBinom m (k + 1) + Polynomial.X ^ (m - k) * qBinom m k

private lemma qBinom_of_gt : ∀ {m k : ℕ}, m < k → qBinom m k = 0
  | 0, k + 1, _ => rfl
  | m + 1, k + 1, h => by
      simp [qBinom, qBinom_of_gt (by omega : m < k + 1), qBinom_of_gt (by omega : m < k)]

private lemma qBinom_self : ∀ m : ℕ, qBinom m m = 1
  | 0 => rfl
  | m + 1 => by simp [qBinom, qBinom_of_gt (Nat.lt_succ_self m), qBinom_self m]

private noncomputable def qFact (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ j)

private lemma qFact_zero : qFact 0 = 1 := by simp [qFact]

private lemma qFact_succ (n : ℕ) : qFact (n + 1) = qFact n * (1 - Polynomial.X ^ (n + 1)) := by
  unfold qFact
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos n)]

private lemma qFact_ne_zero (n : ℕ) : qFact n ≠ 0 := by
  have h1 : Polynomial.coeff (qFact n) 0 = 1 := by
    induction n with
    | zero => simp [qFact_zero]
    | succ k ih =>
        rw [qFact_succ, Polynomial.mul_coeff_zero, ih, one_mul, Polynomial.coeff_sub,
          Polynomial.coeff_one_zero, Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]
  intro h
  rw [h, Polynomial.coeff_zero] at h1
  exact one_ne_zero h1.symm

private lemma qBinom_factorial : ∀ (m k : ℕ), k ≤ m →
    qFact k * qFact (m - k) * qBinom m k = qFact m
  | m, 0, _ => by simp [qBinom, qFact_zero]
  | 0, k + 1, h => by omega
  | m + 1, k + 1, h => by
      by_cases hkm : k = m
      · subst hkm
        simp [qBinom_self, qFact_zero]
      · have hlt : k < m := by omega
        rw [qBinom, mul_add]
        have h1 : qFact (k + 1) * qFact (m + 1 - (k + 1)) * qBinom m (k + 1) =
            qFact m * (1 - Polynomial.X ^ (m - k)) := by
          have hsub : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
          rw [hsub, qFact_succ (m - (k + 1)),
            show m - (k + 1) + 1 = m - k by omega,
            show qFact (k + 1) * (qFact (m - (k + 1)) * (1 - Polynomial.X ^ (m - k))) *
                qBinom m (k + 1) =
              (qFact (k + 1) * qFact (m - (k + 1)) * qBinom m (k + 1)) *
                (1 - Polynomial.X ^ (m - k)) by ring,
            qBinom_factorial m (k + 1) (by omega)]
        have h2 : qFact (k + 1) * qFact (m + 1 - (k + 1)) *
            (Polynomial.X ^ (m - k) * qBinom m k) =
            qFact m * (Polynomial.X ^ (m - k) * (1 - Polynomial.X ^ (k + 1))) := by
          rw [qFact_succ k, show m + 1 - (k + 1) = m - k by omega,
            show qFact k * (1 - Polynomial.X ^ (k + 1)) * qFact (m - k) *
                (Polynomial.X ^ (m - k) * qBinom m k) =
              (qFact k * qFact (m - k) * qBinom m k) *
                (Polynomial.X ^ (m - k) * (1 - Polynomial.X ^ (k + 1))) by ring,
            qBinom_factorial m k (by omega)]
        rw [h1, h2, ← mul_add, qFact_succ m]
        congr 1
        have hxp : (Polynomial.X : Polynomial ℤ) ^ (m - k) * Polynomial.X ^ (k + 1) =
            Polynomial.X ^ (m + 1) := by
          rw [← pow_add, show m - k + (k + 1) = m + 1 by omega]
        rw [← hxp]
        ring

private lemma qBinom_symm (m k : ℕ) (hk : k ≤ m) : qBinom m (m - k) = qBinom m k := by
  have h1 := qBinom_factorial m (m - k) (Nat.sub_le m k)
  have h2 := qBinom_factorial m k hk
  rw [Nat.sub_sub_self hk, mul_comm (qFact (m - k)) (qFact k)] at h1
  exact mul_left_cancel₀ (mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero (m - k))) (h1.trans h2.symm)

private lemma prod_one_sub_X_pow_coeff_low (a b d : ℕ) (hd : d < a) :
    Polynomial.coeff (∏ i ∈ Finset.Icc a b, (1 - (Polynomial.X : Polynomial ℤ) ^ i)) d =
      Polynomial.coeff (1 : Polynomial ℤ) d := by
  have haux : ∀ s : Finset ℕ, (∀ i ∈ s, d < i) →
      Polynomial.coeff (∏ i ∈ s, (1 - (Polynomial.X : Polynomial ℤ) ^ i)) d =
        Polynomial.coeff (1 : Polynomial ℤ) d := by
    intro s
    refine Finset.induction_on s (by simp) ?_
    intro j t hjt ih hs
    have hjd : d < j := hs j (Finset.mem_insert_self j t)
    have iht := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hjt, sub_mul, one_mul, Polynomial.coeff_sub, iht,
      mul_comm (Polynomial.X ^ j), Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero]
  exact haux (Finset.Icc a b) fun i hi => lt_of_lt_of_le hd (Finset.mem_Icc.mp hi).1

private lemma qFact_mul_qBinom_stabilize (N r d : ℕ) (hr : r ≤ N) (hd : d ≤ N - r) :
    Polynomial.coeff (qFact N * qBinom (2 * N) (N + r)) d =
      Polynomial.coeff (1 : Polynomial ℤ) d := by
  have hfac := qBinom_factorial (2 * N) (N + r) (by omega)
  rw [show 2 * N - (N + r) = N - r by omega] at hfac
  have hsplit2N : qFact (2 * N) =
      qFact (N + r) * ∏ i ∈ Finset.Icc (N + r + 1) (2 * N), (1 - Polynomial.X ^ i) := by
    unfold qFact
    have hu : Finset.Icc 1 (2 * N) =
        Finset.Icc 1 (N + r) ∪ Finset.Icc (N + r + 1) (2 * N) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 1 (N + r)) (Finset.Icc (N + r + 1) (2 * N)) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    rw [hu, Finset.prod_union hdj]
  have hcancel : qFact (N - r) * qBinom (2 * N) (N + r) =
      ∏ i ∈ Finset.Icc (N + r + 1) (2 * N), (1 - Polynomial.X ^ i) :=
    mul_left_cancel₀ (qFact_ne_zero (N + r)) (by rw [← mul_assoc, hfac, hsplit2N])
  have hsplitN : qFact N =
      qFact (N - r) * ∏ i ∈ Finset.Icc (N - r + 1) N, (1 - Polynomial.X ^ i) := by
    unfold qFact
    have hu : Finset.Icc 1 N = Finset.Icc 1 (N - r) ∪ Finset.Icc (N - r + 1) N := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 1 (N - r)) (Finset.Icc (N - r + 1) N) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
    rw [hu, Finset.prod_union hdj]
  have hprod : qFact N * qBinom (2 * N) (N + r) =
      (∏ i ∈ Finset.Icc (N - r + 1) N, (1 - Polynomial.X ^ i)) *
        (∏ i ∈ Finset.Icc (N + r + 1) (2 * N), (1 - Polynomial.X ^ i)) := by
    rw [hsplitN,
      show qFact (N - r) * (∏ i ∈ Finset.Icc (N - r + 1) N, (1 - Polynomial.X ^ i)) *
          qBinom (2 * N) (N + r) =
        (∏ i ∈ Finset.Icc (N - r + 1) N, (1 - Polynomial.X ^ i)) *
          (qFact (N - r) * qBinom (2 * N) (N + r)) by ring,
      hcancel]
  rw [hprod, Polynomial.coeff_mul]
  by_cases hd0 : d = 0
  · subst hd0
    simp [prod_one_sub_X_pow_coeff_low (N - r + 1) N 0 (by omega),
      prod_one_sub_X_pow_coeff_low (N + r + 1) (2 * N) 0 (by omega)]
  · rw [Polynomial.coeff_one, if_neg hd0]
    refine Finset.sum_eq_zero fun p hp => ?_
    replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [prod_one_sub_X_pow_coeff_low (N - r + 1) N p.1 (by omega),
      prod_one_sub_X_pow_coeff_low (N + r + 1) (2 * N) p.2 (by omega)]
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 ≠ 0 := by omega
      simp [Polynomial.coeff_one, hp2]
    · simp [Polynomial.coeff_one, hp1]

private lemma cauchy_q_binomial (m : ℕ) :
    (∏ j ∈ Finset.range m,
        (1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ j) *
          (Polynomial.X : Polynomial (Polynomial ℤ)))) =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (k * (k - 1) / 2) * qBinom m k) *
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ k := by
  induction m with
  | zero => simp [qBinom]
  | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      refine Polynomial.ext fun k => ?_
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [mul_add, mul_one, Polynomial.coeff_add,
        show (∑ k ∈ Finset.range (n + 1),
            Polynomial.C (Polynomial.X ^ (k * (k - 1) / 2) * qBinom n k) * Polynomial.X ^ k) *
            (Polynomial.C (Polynomial.X ^ n) * Polynomial.X) =
          Polynomial.C (Polynomial.X ^ n) *
            ((∑ k ∈ Finset.range (n + 1),
              Polynomial.C (Polynomial.X ^ (k * (k - 1) / 2) * qBinom n k) * Polynomial.X ^ k) *
              Polynomial.X) by ring,
        Polynomial.coeff_C_mul]
      cases k with
      | zero =>
          rw [Polynomial.coeff_mul_X_zero]
          simp [Polynomial.finsetSum_coeff, qBinom]
      | succ j =>
          rw [Polynomial.coeff_mul_X]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          by_cases hj : j ≤ n
          · have h2 : j ∈ Finset.range (n + 1) := by simp; omega
            have h3 : j + 1 ∈ Finset.range (n + 1 + 1) := by simp; omega
            have htri : n + j * (j - 1) / 2 = (j + 1) * j / 2 + (n - j) := by
              have he1 : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
                cases j with
                | zero => simp
                | succ t =>
                    simpa [mul_comm] using
                      Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
              have he2 : 2 * ((j + 1) * j / 2) = (j + 1) * j := by
                simpa [mul_comm] using Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
              have : j * (j - 1) + 2 * j = (j + 1) * j := by
                cases j with
                | zero => simp
                | succ t => simp; ring
              omega
            have hsum_eq : ∀ (M t : ℕ),
                (∑ i ∈ Finset.range M,
                  if t = i then (Polynomial.X : Polynomial ℤ) ^ (i * (i - 1) / 2) * qBinom n i
                  else 0) =
                if t < M then (Polynomial.X : Polynomial ℤ) ^ (t * (t - 1) / 2) * qBinom n t
                else 0 := by
              intro M t
              by_cases ht : t < M
              · rw [Finset.sum_eq_single t (fun b _ hb => if_neg (Ne.symm hb))
                  (fun h => absurd (Finset.mem_range.mpr ht) h), if_pos rfl, if_pos ht]
              · rw [if_neg ht]
                exact Finset.sum_eq_zero fun b hb =>
                  if_neg (by intro heq; exact ht (heq ▸ Finset.mem_range.mp hb))
            have hsum_rhs : (∑ i ∈ Finset.range (n + 2),
                if j + 1 = i then
                  (Polynomial.X : Polynomial ℤ) ^ (i * (i - 1) / 2) * qBinom (n + 1) i
                else 0) =
                (Polynomial.X : Polynomial ℤ) ^ ((j + 1) * j / 2) * qBinom (n + 1) (j + 1) := by
              rw [Finset.sum_eq_single (j + 1) (fun b _ hb => if_neg (Ne.symm hb))
                (fun h => absurd h3 h), if_pos rfl, Nat.add_sub_cancel]
            rw [hsum_eq (n + 1) (j + 1), hsum_eq (n + 1) j, if_pos (by omega : j < n + 1),
              hsum_rhs, qBinom, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, htri]
            by_cases hlt : j < n
            · rw [if_pos (by omega : j + 1 < n + 1), Nat.add_sub_cancel]
            · have hjn : j = n := by omega
              subst hjn
              simp [qBinom_of_gt (Nat.lt_succ_self j)]
          · have hgt : n + 1 < j + 1 := by omega
            have hz1 : (∑ i ∈ Finset.range (n + 1),
                if j + 1 = i then (Polynomial.X : Polynomial ℤ) ^ (i * (i - 1) / 2) * qBinom n i
                else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => if_neg (by simp at hi; omega)
            have hz2 : (∑ i ∈ Finset.range (n + 1),
                if j = i then (Polynomial.X : Polynomial ℤ) ^ (i * (i - 1) / 2) * qBinom n i
                else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => if_neg (by simp at hi; omega)
            have hz3 : (∑ i ∈ Finset.range (n + 2),
                if j + 1 = i then
                  (Polynomial.X : Polynomial ℤ) ^ (i * (i - 1) / 2) * qBinom (n + 1) i
                else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => if_neg (by simp at hi; omega)
            rw [hz1, hz2, hz3, mul_zero, add_zero]

private def triExp (N k : ℕ) : ℕ :=
  if N ≤ k then (k - N) * (k - N - 1) / 2 else (N - k) * (N - k + 1) / 2

private lemma triExp_identity (N k : ℕ) (hk : k ≤ 2 * N) :
    triExp N k + N * k = N * (N + 1) / 2 + k * (k - 1) / 2 := by
  have heN : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self N).two_dvd
  have hek : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    cases k with
    | zero => simp
    | succ t => simpa [mul_comm] using Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
  unfold triExp
  by_cases h : N ≤ k
  · rw [if_pos h]
    set r := k - N
    have hkN : k = N + r := by omega
    have her : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
      cases r with
      | zero => simp
      | succ t => simpa [mul_comm] using Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
    suffices 2 * (r * (r - 1) / 2 + N * k) = 2 * (N * (N + 1) / 2 + k * (k - 1) / 2) by omega
    rw [mul_add, mul_add, her, heN, hek]
    rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hrpos
    · rw [← hr0, add_zero] at hkN
      rw [← hr0, hkN]
      cases N with
      | zero => simp
      | succ u => simp; ring
    · obtain ⟨t, hrt⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      have hkt : k = N + t + 1 := by omega
      rw [hrt, hkt]
      simp only [Nat.add_sub_cancel]
      ring
  · rw [if_neg h]
    set s := N - k
    have hNk : N = k + s := by omega
    have hes : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
    suffices 2 * (s * (s + 1) / 2 + N * k) = 2 * (N * (N + 1) / 2 + k * (k - 1) / 2) by omega
    calc
      2 * (s * (s + 1) / 2 + N * k) = 2 * (s * (s + 1) / 2) + 2 * (N * k) := by ring
      _ = s * (s + 1) + 2 * (N * k) := by rw [hes]
      _ = N * (N + 1) + k * (k - 1) := by
          cases k with
          | zero => simp [hNk]
          | succ t => rw [Nat.add_sub_cancel, hNk]; ring
      _ = 2 * (N * (N + 1) / 2) + 2 * (k * (k - 1) / 2) := by rw [heN, hek]
      _ = 2 * (N * (N + 1) / 2 + k * (k - 1) / 2) := by ring

private lemma finite_jacobi_clean (N : ℕ) :
    (∏ b ∈ Finset.Icc 1 N,
        (Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ b) -
          (Polynomial.X : Polynomial (Polynomial ℤ)))) *
      (∏ a ∈ Finset.range N,
        (1 - Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ a) *
          (Polynomial.X : Polynomial (Polynomial ℤ)))) =
      ∑ k ∈ Finset.range (2 * N + 1),
        Polynomial.C ((-1 : Polynomial ℤ) ^ k *
          (Polynomial.X : Polynomial ℤ) ^ triExp N k * qBinom (2 * N) k) *
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ k := by
  let q : Polynomial ℤ := Polynomial.X
  let Z : Polynomial (Polynomial ℤ) := Polynomial.X
  let sc : Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial ℤ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (q ^ N) * Z)
  have hsc_coeff : ∀ (R : Polynomial (Polynomial ℤ)) (k : ℕ),
      Polynomial.coeff (sc R) k = q ^ (N * k) * Polynomial.coeff R k := by
    intro R k
    induction R using Polynomial.induction_on' with
    | add R₁ R₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add, mul_add]
    | monomial i c =>
        rw [show sc (Polynomial.monomial i c) =
            Polynomial.C (c * q ^ (N * i)) * Z ^ i by
          simp only [sc, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow,
            ← map_pow, ← pow_mul, ← mul_assoc, ← map_mul]]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
        by_cases h : i = k
        · subst h; simp [mul_comm]
        · have h' : k ≠ i := Ne.symm h; simp [h, h']
  have hsc_inj : Function.Injective sc := by
    intro P Q hPQ
    refine Polynomial.ext fun k => ?_
    have hk := congr_arg (Polynomial.coeff · k) hPQ
    rw [hsc_coeff P k, hsc_coeff Q k] at hk
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hk
  have hsum_b : ∀ M : ℕ, (∑ b ∈ Finset.Icc 1 M, b) = M * (M + 1) / 2 := by
    intro M
    induction M with
    | zero => simp
    | succ t ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), ih]
        have he1 : 2 * (t * (t + 1) / 2) = t * (t + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
        have he2 : 2 * ((t + 1) * (t + 1 + 1) / 2) = (t + 1) * (t + 1 + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self (t + 1)).two_dvd
        have hlin : 2 * (t * (t + 1) / 2 + (t + 1)) = 2 * ((t + 1) * (t + 1 + 1) / 2) := by
          calc
            2 * (t * (t + 1) / 2 + (t + 1)) = 2 * (t * (t + 1) / 2) + 2 * (t + 1) := by ring
            _ = t * (t + 1) + 2 * (t + 1) := by rw [he1]
            _ = (t + 1) * (t + 1 + 1) := by ring
            _ = 2 * ((t + 1) * (t + 1 + 1) / 2) := he2.symm
        omega
  have hlhs1 : sc (∏ b ∈ Finset.Icc 1 N, (Polynomial.C (q ^ b) - Z)) =
      Polynomial.C (q ^ (N * (N + 1) / 2)) *
        ∏ j ∈ Finset.range N, (1 - Polynomial.C (q ^ j) * Z) := by
    rw [map_prod]
    have hterm : ∀ b ∈ Finset.Icc 1 N,
        sc (Polynomial.C (q ^ b) - Z) =
          Polynomial.C (q ^ b) * (1 - Polynomial.C (q ^ (N - b)) * Z) := by
      intro b hb
      have hbN : b ≤ N := (Finset.mem_Icc.mp hb).2
      have hs1 : sc (Polynomial.C (q ^ b) - Z) =
          Polynomial.C (q ^ b) - Polynomial.C (q ^ N) * Z := by
        rw [map_sub]
        simp only [sc, Z, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [hs1]
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hbN]
    have hqprod : (∏ x ∈ Finset.Icc 1 N, q ^ x) = q ^ (∑ x ∈ Finset.Icc 1 N, x) :=
      Finset.prod_pow_eq_pow_sum (Finset.Icc 1 N) (fun x => x) q
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod, hqprod, hsum_b N]
    congr 1
    exact Finset.prod_bij (fun b _ => N - b)
      (fun b hb => by simp at hb ⊢; omega)
      (fun a ha b hb h => by simp at ha hb; omega)
      (fun j hj => ⟨N - j, by simp at hj ⊢; omega, by simp at hj; omega⟩)
      (fun _ _ => rfl)
  have hlhs2 : sc (∏ a ∈ Finset.range N, (1 - Polynomial.C (q ^ a) * Z)) =
      ∏ j ∈ Finset.Ico N (2 * N), (1 - Polynomial.C (q ^ j) * Z) := by
    rw [map_prod]
    refine Finset.prod_bij (fun a _ => a + N)
      (fun a ha => by simp at ha ⊢; omega)
      (fun a _ b _ h => by omega)
      (fun j hj => ⟨j - N, by simp at hj ⊢; omega, by simp at hj; omega⟩) ?_
    intro a _
    have hs2 : sc (1 - Polynomial.C (q ^ a) * Z) =
        1 - Polynomial.C (q ^ a) * (Polynomial.C (q ^ N) * Z) := by
      rw [map_sub, map_one, map_mul]
      simp only [sc, Z, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hs2]
    rw [← mul_assoc, ← map_mul, ← pow_add]
  have hmerge : (∏ j ∈ Finset.range N, (1 - Polynomial.C (q ^ j) * Z)) *
      (∏ j ∈ Finset.Ico N (2 * N), (1 - Polynomial.C (q ^ j) * Z)) =
      Polynomial.eval₂RingHom Polynomial.C (-Z)
        (∏ j ∈ Finset.range (2 * N), (1 + Polynomial.C (q ^ j) * Z)) := by
    have hu : Finset.range (2 * N) = Finset.range N ∪ Finset.Ico N (2 * N) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range N) (Finset.Ico N (2 * N)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
    rw [map_prod, hu, Finset.prod_union hdj]
    have h1 : ∀ j : ℕ, 1 - Polynomial.C (q ^ j) * Z =
        (Polynomial.eval₂RingHom Polynomial.C (-Z)) (1 + Polynomial.C (q ^ j) * Z) := by
      intro j
      rw [map_add, map_one, map_mul]
      simp only [Z, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      ring
    congr 1 <;> exact Finset.prod_congr rfl fun j _ => h1 j
  apply hsc_inj
  rw [map_mul, hlhs1, hlhs2, mul_assoc, hmerge, cauchy_q_binomial (2 * N), map_sum,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2N : k ≤ 2 * N := by simp at hk; omega
  have hevl : (Polynomial.eval₂RingHom Polynomial.C (-Z))
      (Polynomial.C (q ^ (k * (k - 1) / 2) * qBinom (2 * N) k) * Z ^ k) =
      Polynomial.C (q ^ (k * (k - 1) / 2) * qBinom (2 * N) k) * (-Z) ^ k := by
    rw [map_mul, map_pow]
    simp only [Z, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  have hevr : sc (Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ triExp N k * qBinom (2 * N) k) *
      Z ^ k) =
      Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ triExp N k * qBinom (2 * N) k) *
        (Polynomial.C (q ^ N) * Z) ^ k := by
    rw [map_mul, map_pow]
    simp only [sc, Z, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [hevl, hevr]
  have hneg : (-Z) ^ k = Polynomial.C ((-1 : Polynomial ℤ) ^ k) * Z ^ k := by
    rw [show -Z = Polynomial.C (-1 : Polynomial ℤ) * Z by
      rw [map_neg, map_one]; ring, mul_pow, ← map_pow]
  have hscZ : (Polynomial.C (q ^ N) * Z) ^ k = Polynomial.C (q ^ (N * k)) * Z ^ k := by
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hneg, hscZ]
  have hcexp := triExp_identity N k hk2N
  calc
    Polynomial.C (q ^ (N * (N + 1) / 2)) *
        (Polynomial.C (q ^ (k * (k - 1) / 2) * qBinom (2 * N) k) *
          (Polynomial.C ((-1 : Polynomial ℤ) ^ k) * Z ^ k))
        = Polynomial.C ((-1 : Polynomial ℤ) ^ k *
            q ^ (N * (N + 1) / 2 + k * (k - 1) / 2) * qBinom (2 * N) k) * Z ^ k := by
          simp only [← mul_assoc, ← map_mul, pow_add]
          congr 2; ring
    _ = Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ (triExp N k + N * k) * qBinom (2 * N) k) *
          Z ^ k := by rw [hcexp]
    _ = Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ triExp N k * qBinom (2 * N) k) *
          (Polynomial.C (q ^ (N * k)) * Z ^ k) := by
          simp only [← mul_assoc, ← map_mul, pow_add]
          congr 2; ring

private lemma poly_to_ps_coeff (p : Polynomial ℤ) (d : ℕ) :
    PowerSeries.coeff d (p : PowerSeries ℤ) = Polynomial.coeff p d :=
  Polynomial.coeff_coe p d

private lemma coe_poly_prod {ι : Type*} (t : Finset ι) (f : ι → Polynomial ℤ) :
    ((∏ i ∈ t, f i : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ i ∈ t, (f i : PowerSeries ℤ) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) f t

private lemma jacobi_cube_poly_identity (N : ℕ) (hN1 : 1 ≤ N) :
    qFact N ^ 3 =
      (-1 : Polynomial ℤ) ^ (N + 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ N) *
        ∑ k ∈ Finset.Icc 1 (2 * N),
          (k : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k *
            (Polynomial.X : Polynomial ℤ) ^ triExp N k *
            (qFact N * qBinom (2 * N) k) := by
  let q : Polynomial ℤ := Polynomial.X
  let Z : Polynomial (Polynomial ℤ) := Polynomial.X
  have hid := congr_arg (fun P : Polynomial (Polynomial ℤ) =>
    Polynomial.eval 1 (Polynomial.derivative P)) (finite_jacobi_clean N)
  have hlhs : Polynomial.eval 1
      (Polynomial.derivative
        ((∏ b ∈ Finset.Icc 1 N, (Polynomial.C (q ^ b) - Z)) *
          (∏ a ∈ Finset.range N, (1 - Polynomial.C (q ^ a) * Z)))) =
      (-1 : Polynomial ℤ) ^ (N + 1) * qFact N * qFact (N - 1) := by
    have hsplit : (∏ a ∈ Finset.range N, (1 - Polynomial.C (q ^ a) * Z)) =
        (1 - Z) * ∏ a ∈ Finset.Icc 1 (N - 1), (1 - Polynomial.C (q ^ a) * Z) := by
      cases N with
      | zero => omega
      | succ t =>
          rw [Finset.prod_range_succ']
          simp only [pow_zero, map_one, one_mul, Nat.add_sub_cancel, mul_comm (1 - Z)]
          congr 1
          exact Finset.prod_bij (fun a _ => a + 1)
            (fun a ha => by simp at ha ⊢; omega)
            (fun a _ b _ h => by omega)
            (fun j hj => ⟨j - 1, by simp at hj ⊢; omega, by simp at hj; omega⟩)
            (fun _ _ => rfl)
    let Q : Polynomial (Polynomial ℤ) :=
      (∏ b ∈ Finset.Icc 1 N, (Polynomial.C (q ^ b) - Z)) *
        (∏ a ∈ Finset.Icc 1 (N - 1), (1 - Polynomial.C (q ^ a) * Z))
    have hrew : (∏ b ∈ Finset.Icc 1 N, (Polynomial.C (q ^ b) - Z)) *
        (∏ a ∈ Finset.range N, (1 - Polynomial.C (q ^ a) * Z)) = (1 - Z) * Q := by
      rw [hsplit]; dsimp only [Q]; ring
    have hev0 : Polynomial.eval 1 (1 - Z) = 0 := by simp [Z]
    have hdz : Polynomial.derivative (1 - Z) = -1 := by simp [Z]
    have hdm : Polynomial.eval 1 (Polynomial.derivative ((1 - Z) * Q)) =
        -Polynomial.eval 1 Q := by
      rw [Polynomial.derivative_mul, Polynomial.eval_add]
      have h1 : Polynomial.eval 1 (Polynomial.derivative (1 - Z) * Q) = -Polynomial.eval 1 Q := by
        rw [Polynomial.eval_mul, hdz, Polynomial.eval_neg, Polynomial.eval_one, neg_one_mul]
      have h2 : Polynomial.eval 1 ((1 - Z) * Polynomial.derivative Q) = 0 := by
        rw [Polynomial.eval_mul, hev0, zero_mul]
      rw [h1, h2, add_zero]
    rw [hrew, hdm]
    simp only [Q, Z, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, mul_one]
    have hb : (∏ b ∈ Finset.Icc 1 N, (q ^ b - 1)) = (-1 : Polynomial ℤ) ^ N * qFact N := by
      have : ∀ b ∈ Finset.Icc 1 N, q ^ b - 1 = (-1 : Polynomial ℤ) * (1 - q ^ b) :=
        fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, show N + 1 - 1 = N by omega]
      rfl
    rw [hb, pow_succ]
    dsimp only [qFact, q]
    ring
  have hrhs : Polynomial.eval 1
      (Polynomial.derivative
        (∑ k ∈ Finset.range (2 * N + 1),
          Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ triExp N k * qBinom (2 * N) k) * Z ^ k)) =
      ∑ k ∈ Finset.Icc 1 (2 * N),
        (k : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k * q ^ triExp N k * qBinom (2 * N) k := by
    rw [map_sum, Polynomial.eval_finsetSum, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * N + 1), ico_one_succ]
    simp only [pow_zero, mul_one, Polynomial.derivative_C, Polynomial.eval_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    ring
  rw [hlhs, hrhs] at hid
  -- Multiply both sides by (-1)^(N+1) * (1 - q^N) * qFact N to get qFact N ^ 3.
  have hcube : qFact N ^ 3 =
      (-1 : Polynomial ℤ) ^ (N + 1) * (1 - q ^ N) *
        ∑ k ∈ Finset.Icc 1 (2 * N),
          (k : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k * q ^ triExp N k *
            (qFact N * qBinom (2 * N) k) := by
    have hqN : qFact N = qFact (N - 1) * (1 - q ^ N) := by
      cases N with
      | zero => omega
      | succ t => simpa [q] using qFact_succ t
    have hsign : (-1 : Polynomial ℤ) ^ (N + 1) * (-1 : Polynomial ℤ) ^ (N + 1) = 1 := by
      rw [← pow_add, ← two_mul]; simp
    calc
      qFact N ^ 3
          = (-1 : Polynomial ℤ) ^ (N + 1) * (1 - q ^ N) * qFact N *
              ((-1 : Polynomial ℤ) ^ (N + 1) * qFact N * qFact (N - 1)) := by
            calc
              qFact N ^ 3 = qFact N ^ 2 * (qFact (N - 1) * (1 - q ^ N)) := by
                  rw [pow_succ, hqN]
              _
                  = ((-1 : Polynomial ℤ) ^ (N + 1) * (-1 : Polynomial ℤ) ^ (N + 1)) *
                      qFact N ^ 2 * qFact (N - 1) * (1 - q ^ N) := by rw [hsign, one_mul]; ring
              _ = _ := by ring
      _ = _ := by
            rw [hid, mul_assoc ((-1 : Polynomial ℤ) ^ (N + 1) * (1 - q ^ N)), Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ => by ring
  exact hcube

/-- Self-contained proof of Jacobi's cube product identity:
`∏_{k ≥ 1} (1 - q^k)^3 = ∑_{m ≥ 0} (-1)^m * (2*m + 1) * q^(m*(m + 1)/2) = J(q)` in
`PowerSeries ℤ`, stated with exact finite truncation for every `N` and every degree `d < N`. -/
theorem jacobi_cube_product_identity (N d : ℕ) (hd : d < N) :
    PowerSeries.coeff d (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) ^ 3) =
      PowerSeries.coeff d jacobiCube := by
  have hN1 : 1 ≤ N := by omega
  -- Differentiate `finite_jacobi_clean N` in Z and evaluate at Z = 1.
  let q : Polynomial ℤ := Polynomial.X
  have hcube := jacobi_cube_poly_identity N hN1
  -- Take `Polynomial.coeff · d` with `d < N`: (1 - q^N) acts as 1 at degree d < N.
  have h1qN : ∀ P : Polynomial ℤ, Polynomial.coeff ((1 - q ^ N) * P) d = Polynomial.coeff P d := by
    intro P
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_comm, Polynomial.coeff_mul_X_pow',
      if_neg (by omega), sub_zero]
  have hstab_k : ∀ k ∈ Finset.Icc 1 (2 * N),
      Polynomial.coeff (q ^ triExp N k * (qFact N * qBinom (2 * N) k)) d =
        Polynomial.coeff (q ^ triExp N k) d := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hle : triExp N k ≤ d
    · rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos hle]
      have hstab : Polynomial.coeff (qFact N * qBinom (2 * N) k) (d - triExp N k) =
          Polynomial.coeff (1 : Polynomial ℤ) (d - triExp N k) := by
        by_cases hNk : N ≤ k
        · set r := k - N
          have hrN : r ≤ N := by omega
          have hkN : k = N + r := by omega
          have hte : triExp N k = r * (r - 1) / 2 := by simp [triExp, hNk, r]
          have hbound : d - triExp N k ≤ N - r := by
            rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hrpos
            · omega
            · obtain ⟨m, hrm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
              rw [hrm, Nat.add_sub_cancel] at hte
              have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
                simpa [mul_comm] using Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
              have hm : m ≤ (m + 1) * m / 2 := by nlinarith
              omega
          simpa only [← hkN] using qFact_mul_qBinom_stabilize N r (d - triExp N k) hrN hbound
        · set s := N - k
          have hsN : s ≤ N := by omega
          have hsym : qBinom (2 * N) k = qBinom (2 * N) (N + s) := by
            rw [← qBinom_symm (2 * N) k (by omega), show 2 * N - k = N + s by omega]
          have hte : triExp N k = s * (s + 1) / 2 := by simp [triExp, hNk, s]
          have hbound : d - triExp N k ≤ N - s := by
            have h2 : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
            have hs : s ≤ s * (s + 1) / 2 := by nlinarith
            omega
          rw [hsym]
          exact qFact_mul_qBinom_stabilize N s (d - triExp N k) hsN hbound
      rw [hstab, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      by_cases h : d - triExp N k = 0
      · have heq : d = triExp N k := by omega
        simp [heq]
      · have hne : d ≠ triExp N k := by omega
        simp [h, hne]
    · rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg hle, Polynomial.coeff_X_pow,
        if_neg (by omega)]
  have hpoly : Polynomial.coeff (qFact N ^ 3) d = PowerSeries.coeff d jacobiCube := by
    rw [hcube, mul_assoc,
      show (-1 : Polynomial ℤ) ^ (N + 1) = Polynomial.C ((-1 : ℤ) ^ (N + 1)) by simp,
      Polynomial.coeff_C_mul, h1qN, Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.Icc 1 (2 * N),
        Polynomial.coeff ((k : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k * q ^ triExp N k *
            (qFact N * qBinom (2 * N) k)) d =
          (k : ℤ) * (-1 : ℤ) ^ k * Polynomial.coeff (q ^ triExp N k) d := by
      intro k hk
      rw [mul_assoc ((k : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k),
        show (k : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k =
          Polynomial.C ((k : ℤ) * (-1 : ℤ) ^ k) by simp,
        Polynomial.coeff_C_mul, hstab_k k hk]
    rw [Finset.sum_congr rfl hterm]
    -- Split Icc 1 (2*N) into {N - m : m ∈ range N} ∪ {N + 1 + m : m ∈ range N}.
    have hpart : Finset.Icc 1 (2 * N) =
        (Finset.range N).image (fun m => N - m) ∪
          (Finset.range N).image (fun m => N + 1 + m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hk
        by_cases h : k ≤ N
        · exact Or.inl ⟨N - k, by omega, by omega⟩
        · exact Or.inr ⟨k - N - 1, by omega, by omega⟩
      · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
    have hdj : Disjoint ((Finset.range N).image (fun m => N - m))
        ((Finset.range N).image (fun m => N + 1 + m)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_range]
      rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
      omega
    rw [hpart, Finset.sum_union hdj,
      Finset.sum_image (fun a ha b hb h => by simp at ha hb; omega),
      Finset.sum_image (fun a _ b _ h => by omega),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    have hpair : ∀ m ∈ Finset.range N,
        (-1 : ℤ) ^ (N + 1) *
          (((N - m : ℕ) : ℤ) * (-1 : ℤ) ^ (N - m) * Polynomial.coeff (q ^ triExp N (N - m)) d +
           ((N + 1 + m : ℕ) : ℤ) * (-1 : ℤ) ^ (N + 1 + m) *
             Polynomial.coeff (q ^ triExp N (N + 1 + m)) d) =
        if m * (m + 1) / 2 = d then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0 := by
      intro m hm
      have hmN : m < N := Finset.mem_range.mp hm
      have hte1 : triExp N (N - m) = m * (m + 1) / 2 := by
        unfold triExp
        cases m with
        | zero => simp
        | succ t => rw [if_neg (by omega), show N - (N - (t + 1)) = t + 1 by omega]
      have hte2 : triExp N (N + 1 + m) = m * (m + 1) / 2 := by
        unfold triExp
        rw [if_pos (by omega), show N + 1 + m - N = m + 1 by omega, Nat.add_sub_cancel, mul_comm]
      have hs1 : (-1 : ℤ) ^ (N + 1) * (-1 : ℤ) ^ (N - m) = -((-1 : ℤ) ^ m) := by
        have h : (-1 : ℤ) ^ (N + 1) * (-1 : ℤ) ^ (N - m) * (-1 : ℤ) ^ m = -1 := by
          rw [← pow_add, ← pow_add, show N + 1 + (N - m) + m = 2 * N + 1 by omega, pow_add,
            pow_mul]
          simp
        rcases Nat.even_or_odd m with hme | hmo
        · rw [hme.neg_one_pow, mul_one] at h; rw [hme.neg_one_pow]; exact h
        · rw [hmo.neg_one_pow] at h ⊢; linarith
      have hs2 : (-1 : ℤ) ^ (N + 1) * (-1 : ℤ) ^ (N + 1 + m) = (-1 : ℤ) ^ m := by
        rw [← pow_add, show N + 1 + (N + 1 + m) = 2 * (N + 1) + m by omega, pow_add, pow_mul]
        simp
      rw [hte1, hte2, Polynomial.coeff_X_pow]
      by_cases h : d = m * (m + 1) / 2
      · rw [if_pos h, if_pos h.symm]
        have hcast : ((N - m : ℕ) : ℤ) = (N : ℤ) - (m : ℤ) := Int.ofNat_sub (le_of_lt hmN)
        rw [hcast]
        push_cast
        calc
          (-1 : ℤ) ^ (N + 1) * (((N : ℤ) - (m : ℤ)) * (-1) ^ (N - m) * 1 +
              ((N : ℤ) + 1 + (m : ℤ)) * (-1) ^ (N + 1 + m) * 1)
              = ((N : ℤ) - (m : ℤ)) * ((-1) ^ (N + 1) * (-1) ^ (N - m)) +
                  ((N : ℤ) + 1 + (m : ℤ)) * ((-1) ^ (N + 1) * (-1) ^ (N + 1 + m)) := by ring
          _ = ((N : ℤ) - (m : ℤ)) * (-((-1) ^ m)) + ((N : ℤ) + 1 + (m : ℤ)) * (-1) ^ m := by
                rw [hs1, hs2]
          _ = (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) := by ring
      · have h' : m * (m + 1) / 2 ≠ d := Ne.symm h
        simp [h, h']
    rw [Finset.sum_congr rfl hpair, jacobiCube, PowerSeries.coeff_mk]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnm => ?_).symm
    simp only [Finset.mem_range, not_lt] at hm hnm
    rw [if_neg]
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have : d < m * (m + 1) / 2 := by nlinarith
    omega
  rw [← hpoly, ← poly_to_ps_coeff]
  congr 1
  unfold qFact
  rw [← Finset.prod_pow, coe_poly_prod]
  refine Finset.prod_congr rfl fun k _ => by
    simp [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]

/-- Self-contained proof of Gauss's triangular-number product identity:
`(∏_{k ≥ 1} (1 - q^k)) * ψ(q) = ∏_{k ≥ 1} (1 - q^(2*k))^2` in `PowerSeries ℤ`, stated with exact
finite truncation for every `N` and every degree `d ≤ N`. -/
theorem gauss_psi_product_identity (N d : ℕ) (hd : d ≤ N) :
    PowerSeries.coeff d
        ((∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k)) * gaussPsi) =
      PowerSeries.coeff d
        (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) ^ 2) := by
  let M : ℕ := N + 1
  have hdM : d < M := by omega
  let q : Polynomial ℤ := Polynomial.X
  have hid := congr_arg (Polynomial.eval (-1 : Polynomial ℤ)) (finite_jacobi_clean M)
  have hlhs : Polynomial.eval (-1 : Polynomial ℤ)
      ((∏ b ∈ Finset.Icc 1 M,
          (Polynomial.C (q ^ b) - (Polynomial.X : Polynomial (Polynomial ℤ)))) *
        (∏ a ∈ Finset.range M,
          (1 - Polynomial.C (q ^ a) * (Polynomial.X : Polynomial (Polynomial ℤ))))) =
      2 * (1 + q ^ M) * (∏ k ∈ Finset.Icc 1 N, (1 + q ^ k) ^ 2) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, sub_neg_eq_add, mul_neg, mul_one]
    have h1 : (∏ b ∈ Finset.Icc 1 M, (q ^ b + 1)) =
        (1 + q ^ M) * ∏ k ∈ Finset.Icc 1 N, (1 + q ^ k) := by
      rw [show M = N + 1 from rfl, Finset.prod_Icc_succ_top (Nat.succ_pos N)]
      rw [mul_comm, add_comm (q ^ (N + 1)) 1]
      congr 1
      exact Finset.prod_congr rfl fun k _ => add_comm _ _
    have h2 : (∏ a ∈ Finset.range M, (1 + q ^ a)) =
        2 * ∏ k ∈ Finset.Icc 1 N, (1 + q ^ k) := by
      rw [show M = N + 1 from rfl, Finset.prod_range_succ', pow_zero, one_add_one_eq_two, mul_comm]
      congr 1
      exact Finset.prod_bij (fun a _ => a + 1)
        (fun a ha => by simp at ha ⊢; omega)
        (fun a _ b _ h => by omega)
        (fun k hk => ⟨k - 1, by simp at hk ⊢; omega, by simp at hk; omega⟩)
        (fun _ _ => rfl)
    rw [h1, h2, Finset.prod_pow]
    simp only [sq]
    ring
  have hrhs : Polynomial.eval (-1 : Polynomial ℤ)
      (∑ k ∈ Finset.range (2 * M + 1),
        Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ triExp M k * qBinom (2 * M) k) *
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ k) =
      ∑ k ∈ Finset.range (2 * M + 1), q ^ triExp M k * qBinom (2 * M) k := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1k : (-1 : Polynomial ℤ) ^ k * (-1 : Polynomial ℤ) ^ k = 1 := by
      rw [← mul_pow]; simp
    calc
      (-1 : Polynomial ℤ) ^ k * q ^ triExp M k * qBinom (2 * M) k * (-1 : Polynomial ℤ) ^ k
          = ((-1 : Polynomial ℤ) ^ k * (-1 : Polynomial ℤ) ^ k) *
              (q ^ triExp M k * qBinom (2 * M) k) := by ring
      _ = q ^ triExp M k * qBinom (2 * M) k := by rw [h1k, one_mul]
  rw [hlhs, hrhs] at hid
  -- Multiply both sides by qFact M * qFact N.
  have hprod_eq : 2 * (1 - q ^ (2 * M)) * (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) ^ 2) =
      qFact N * ∑ k ∈ Finset.range (2 * M + 1), q ^ triExp M k * (qFact M * qBinom (2 * M) k) := by
    have hqM : qFact M = qFact N * (1 - q ^ M) := qFact_succ N
    have hdiff : (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) ^ 2) =
        qFact N ^ 2 * ∏ k ∈ Finset.Icc 1 N, (1 + q ^ k) ^ 2 := by
      unfold qFact
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← mul_pow]
      congr 1
      rw [show q ^ (2 * k) = (q ^ k) ^ 2 by rw [mul_comm, pow_mul]]
      dsimp only [q]
      ring
    have h2M : 1 - q ^ (2 * M) = (1 - q ^ M) * (1 + q ^ M) := by
      rw [show q ^ (2 * M) = (q ^ M) ^ 2 by rw [mul_comm, pow_mul]]
      ring
    calc
      2 * (1 - q ^ (2 * M)) * (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) ^ 2)
          = qFact N * qFact M * (2 * (1 + q ^ M) * ∏ k ∈ Finset.Icc 1 N, (1 + q ^ k) ^ 2) := by
            rw [h2M, hdiff, hqM]; ring
      _ = _ := by
            rw [hid, mul_assoc (qFact N), Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ => by ring
  have hsum_coeff : ∀ j : ℕ, j < M →
      Polynomial.coeff
        (∑ k ∈ Finset.range (2 * M + 1), q ^ triExp M k * (qFact M * qBinom (2 * M) k)) j =
      2 * PowerSeries.coeff j gaussPsi := by
    intro j hj
    rw [Polynomial.finsetSum_coeff]
    have hstab : ∀ k ∈ Finset.range (2 * M + 1),
        Polynomial.coeff (q ^ triExp M k * (qFact M * qBinom (2 * M) k)) j =
          Polynomial.coeff (q ^ triExp M k) j := by
      intro k hk
      have hk2 : k ≤ 2 * M := by simp at hk; omega
      by_cases hle : triExp M k ≤ j
      · rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos hle]
        have hst : Polynomial.coeff (qFact M * qBinom (2 * M) k) (j - triExp M k) =
            Polynomial.coeff (1 : Polynomial ℤ) (j - triExp M k) := by
          by_cases hMk : M ≤ k
          · set r := k - M
            have hte : triExp M k = r * (r - 1) / 2 := by simp [triExp, hMk, r]
            have hb : j - triExp M k ≤ M - r := by
              rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hrpos
              · omega
              · obtain ⟨t, hrt⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
                rw [hrt, Nat.add_sub_cancel] at hte
                have h2 : 2 * ((t + 1) * t / 2) = (t + 1) * t := by
                  simpa [mul_comm] using Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
                have : t ≤ (t + 1) * t / 2 := by nlinarith
                omega
            simpa only [show M + r = k by omega] using
              qFact_mul_qBinom_stabilize M r (j - triExp M k) (by omega) hb
          · set s := M - k
            have hsym : qBinom (2 * M) k = qBinom (2 * M) (M + s) := by
              rw [← qBinom_symm (2 * M) k hk2, show 2 * M - k = M + s by omega]
            have hte : triExp M k = s * (s + 1) / 2 := by simp [triExp, hMk, s]
            have hb : j - triExp M k ≤ M - s := by
              have h2 : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
                Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
              have : s ≤ s * (s + 1) / 2 := by nlinarith
              omega
            rw [hsym]
            exact qFact_mul_qBinom_stabilize M s (j - triExp M k) (by omega) hb
        rw [hst, Polynomial.coeff_one, Polynomial.coeff_X_pow]
        by_cases h : j - triExp M k = 0
        · have heq : j = triExp M k := by omega
          rw [if_pos h, if_pos heq]
        · have hne : j ≠ triExp M k := by omega
          rw [if_neg h, if_neg hne]
      · rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg hle, Polynomial.coeff_X_pow,
          if_neg (by omega)]
    rw [Finset.sum_congr rfl hstab, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * M + 1), ico_one_succ]
    have h0 : Polynomial.coeff (q ^ triExp M 0) j = 0 := by
      have hte : triExp M 0 = M * (M + 1) / 2 := by simp [triExp]
      have h2 : 2 * (M * (M + 1) / 2) = M * (M + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self M).two_dvd
      rw [hte, Polynomial.coeff_X_pow, if_neg (by nlinarith)]
    rw [h0, zero_add]
    have hpart : Finset.Icc 1 (2 * M) =
        (Finset.range M).image (fun m => M - m) ∪
          (Finset.range M).image (fun m => M + 1 + m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hk
        by_cases h : k ≤ M
        · exact Or.inl ⟨M - k, by omega, by omega⟩
        · exact Or.inr ⟨k - M - 1, by omega, by omega⟩
      · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
    have hdj : Disjoint ((Finset.range M).image (fun m => M - m))
        ((Finset.range M).image (fun m => M + 1 + m)) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_range]
      rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩; omega
    rw [hpart, Finset.sum_union hdj,
      Finset.sum_image (fun a ha b hb h => by simp at ha hb; omega),
      Finset.sum_image (fun a _ b _ h => by omega)]
    have heq1 : ∀ m ∈ Finset.range M,
        Polynomial.coeff (q ^ triExp M (M - m)) j = if m * (m + 1) / 2 = j then 1 else 0 := by
      intro m hm
      have hmM : m < M := Finset.mem_range.mp hm
      have hte : triExp M (M - m) = m * (m + 1) / 2 := by
        unfold triExp
        cases m with
        | zero => simp
        | succ t => rw [if_neg (by omega), show M - (M - (t + 1)) = t + 1 by omega]
      rw [hte, Polynomial.coeff_X_pow]
      by_cases h : j = m * (m + 1) / 2
      · simp [h]
      · simp [h, Ne.symm h]
    have heq2 : ∀ m ∈ Finset.range M,
        Polynomial.coeff (q ^ triExp M (M + 1 + m)) j = if m * (m + 1) / 2 = j then 1 else 0 := by
      intro m _
      have hte : triExp M (M + 1 + m) = m * (m + 1) / 2 := by
        unfold triExp
        rw [if_pos (by omega), show M + 1 + m - M = m + 1 by omega, Nat.add_sub_cancel, mul_comm]
      rw [hte, Polynomial.coeff_X_pow]
      by_cases h : j = m * (m + 1) / 2
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl heq1, Finset.sum_congr rfl heq2, ← two_mul, gaussPsi,
      PowerSeries.coeff_mk]
    congr 1
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_).symm
    simp only [Finset.mem_range, not_lt] at hm
    have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    rw [if_neg (by nlinarith)]
  have hc := congr_arg (Polynomial.coeff · d) hprod_eq
  have hcl : Polynomial.coeff
      (2 * (1 - q ^ (2 * M)) * (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) ^ 2)) d =
      2 * Polynomial.coeff (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) ^ 2) d := by
    rw [mul_assoc, show (2 : Polynomial ℤ) = Polynomial.C 2 by simp, Polynomial.coeff_C_mul,
      sub_mul, one_mul, Polynomial.coeff_sub, mul_comm (q ^ (2 * M)),
      Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero]
  rw [hcl, Polynomial.coeff_mul] at hc
  have hrhs_c : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
      Polynomial.coeff (qFact N) p.1 *
        Polynomial.coeff
          (∑ k ∈ Finset.range (2 * M + 1), q ^ triExp M k * (qFact M * qBinom (2 * M) k)) p.2) =
      2 * PowerSeries.coeff d
        ((∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k)) * gaussPsi) := by
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hsum_coeff p.2 (by omega)]
    have hqN : Polynomial.coeff (qFact N) p.1 =
        PowerSeries.coeff p.1
          (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k)) := by
      rw [← poly_to_ps_coeff]; congr 1; unfold qFact; rw [coe_poly_prod]
      exact Finset.prod_congr rfl fun k _ => by
        simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    rw [hqN]
    ring
  rw [hrhs_c] at hc
  have hlhs_c : Polynomial.coeff (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) ^ 2) d =
      PowerSeries.coeff d
        (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) ^ 2) := by
    rw [← poly_to_ps_coeff]; congr 1; rw [coe_poly_prod]
    exact Finset.prod_congr rfl fun k _ => by
      simp [q, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  rw [hlhs_c] at hc
  linarith

/-- Self-contained proof of Jacobi's triple product identity for `θ_4(q)`:
`∏_{k ≥ 1} (1 - q^(2*k)) * (1 - q^(2*k - 1))^2 = ∑_{n ∈ ℤ} (-1)^n * q^(n^2) = θ_4(q)` in
`PowerSeries ℤ`, stated with exact finite truncation for every `N` and every degree `d < 2 * N`. -/
theorem jacobi_theta4_product_identity (N d : ℕ) (hd : d < 2 * N) :
    PowerSeries.coeff d
        (∏ k ∈ Finset.Icc 1 N,
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k - 1)) ^ 2) =
      PowerSeries.coeff d theta4Series := by
  let q : Polynomial ℤ := Polynomial.X
  let sqHom : Polynomial ℤ →+* Polynomial ℤ := Polynomial.eval₂RingHom Polynomial.C (q ^ 2)
  let evHom : Polynomial (Polynomial ℤ) →+* Polynomial ℤ := Polynomial.eval₂RingHom sqHom q
  have hid := congr_arg evHom (finite_jacobi_clean N)
  have hsqX : ∀ m : ℕ, sqHom (q ^ m) = q ^ (2 * m) := by
    intro m
    rw [map_pow, show sqHom q = q ^ 2 by simp [sqHom, q], ← pow_mul]
  have hlhs : evHom
      ((∏ b ∈ Finset.Icc 1 N,
          (Polynomial.C (q ^ b) - (Polynomial.X : Polynomial (Polynomial ℤ)))) *
        (∏ a ∈ Finset.range N,
          (1 - Polynomial.C (q ^ a) * (Polynomial.X : Polynomial (Polynomial ℤ))))) =
      (-1 : Polynomial ℤ) ^ N * q ^ N *
        ∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k - 1)) ^ 2 := by
    simp only [evHom, map_mul, map_prod, map_sub, map_one, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, hsqX]
    have h1 : (∏ b ∈ Finset.Icc 1 N, (q ^ (2 * b) - q)) =
        (-1 : Polynomial ℤ) ^ N * q ^ N * ∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k - 1)) := by
      have ht : ∀ b ∈ Finset.Icc 1 N,
          q ^ (2 * b) - q = (-1 : Polynomial ℤ) * q * (1 - q ^ (2 * b - 1)) := by
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have hp : q * q ^ (2 * b - 1) = q ^ (2 * b) := by
          rw [← pow_succ', show 2 * b - 1 + 1 = 2 * b by omega]
        calc
          q ^ (2 * b) - q = q * q ^ (2 * b - 1) - q := by rw [hp]
          _ = (-1 : Polynomial ℤ) * q * (1 - q ^ (2 * b - 1)) := by ring
      rw [Finset.prod_congr rfl ht, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, Nat.card_Icc, show N + 1 - 1 = N by omega]
    have h2 : (∏ a ∈ Finset.range N, (1 - q ^ (2 * a) * q)) =
        ∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k - 1)) :=
      Finset.prod_bij (fun a _ => a + 1)
        (fun a ha => by simp at ha ⊢; omega)
        (fun a _ b _ h => by omega)
        (fun k hk => ⟨k - 1, by simp at hk ⊢; omega, by simp at hk; omega⟩)
        (fun a _ => by rw [← pow_succ, show 2 * (a + 1) - 1 = 2 * a + 1 by omega])
    rw [h1, h2, Finset.prod_pow]
    simp only [sq]
    ring
  have hexp_sq : ∀ k : ℕ, k ≤ 2 * N →
      2 * triExp N k + k = N + (if N ≤ k then (k - N) ^ 2 else (N - k) ^ 2) := by
    intro k hk
    unfold triExp
    by_cases h : N ≤ k
    · rw [if_pos h, if_pos h]
      set r := k - N
      have hr : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
        cases r with
        | zero => simp
        | succ t => simpa [mul_comm] using Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
      rw [hr, show k = N + r by omega]
      cases r with
      | zero => simp
      | succ t => rw [Nat.add_sub_cancel]; ring
    · rw [if_neg h, if_neg h]
      set s := N - k
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd]
      have hNk : N = k + s := by omega
      rw [hNk]; ring
  have hrhs : evHom
      (∑ k ∈ Finset.range (2 * N + 1),
        Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ triExp N k * qBinom (2 * N) k) *
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ k) =
      (-1 : Polynomial ℤ) ^ N * q ^ N *
        ∑ k ∈ Finset.range (2 * N + 1),
          (-1 : Polynomial ℤ) ^ (if N ≤ k then k - N else N - k) *
            q ^ (if N ≤ k then (k - N) ^ 2 else (N - k) ^ 2) * sqHom (qBinom (2 * N) k) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : k ≤ 2 * N := by simp at hk; omega
    have hev : evHom (Polynomial.C ((-1 : Polynomial ℤ) ^ k * q ^ triExp N k *
        qBinom (2 * N) k) * Polynomial.X ^ k) =
        sqHom ((-1 : Polynomial ℤ) ^ k * q ^ triExp N k * qBinom (2 * N) k) * q ^ k := by
      rw [map_mul, map_pow]
      simp only [evHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hev, map_mul, map_mul, map_pow, map_neg, map_one, hsqX]
    have hqpow : q ^ (2 * triExp N k) * q ^ k =
        q ^ N * q ^ (if N ≤ k then (k - N) ^ 2 else (N - k) ^ 2) := by
      rw [← pow_add, hexp_sq k hk2, pow_add]
    have hsgn : (-1 : Polynomial ℤ) ^ k =
        (-1 : Polynomial ℤ) ^ N * (-1 : Polynomial ℤ) ^ (if N ≤ k then k - N else N - k) := by
      by_cases h : N ≤ k
      · rw [if_pos h, ← pow_add, Nat.add_sub_of_le h]
      · rw [if_neg h, ← pow_add, show N + (N - k) = 2 * (N - k) + k by omega, pow_add, pow_mul]
        simp
    calc
      (-1 : Polynomial ℤ) ^ k * q ^ (2 * triExp N k) * sqHom (qBinom (2 * N) k) * q ^ k
          = (-1 : Polynomial ℤ) ^ k * (q ^ (2 * triExp N k) * q ^ k) *
              sqHom (qBinom (2 * N) k) := by ring
      _ = _ := by rw [hqpow, hsgn]; ring
  rw [hlhs, hrhs] at hid
  have hcan : (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k - 1)) ^ 2) =
      ∑ k ∈ Finset.range (2 * N + 1),
        (-1 : Polynomial ℤ) ^ (if N ≤ k then k - N else N - k) *
          q ^ (if N ≤ k then (k - N) ^ 2 else (N - k) ^ 2) * sqHom (qBinom (2 * N) k) := by
    have hnz : (-1 : Polynomial ℤ) ^ N * q ^ N ≠ 0 :=
      mul_ne_zero (by rcases Nat.even_or_odd N with h | h <;> simp [h.neg_one_pow])
        (pow_ne_zero N Polynomial.X_ne_zero)
    exact mul_left_cancel₀ hnz hid
  -- Multiply by sqHom (qFact N) = ∏_{k=1}^N (1 - q^(2*k)) and take coeff d (d < 2*N).
  have hsq_coeff : ∀ (P : Polynomial ℤ) (j : ℕ),
      Polynomial.coeff (sqHom P) j = if 2 ∣ j then Polynomial.coeff P (j / 2) else 0 := by
    intro P j
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.coeff_add, ih₁, ih₂, Polynomial.coeff_add]
        by_cases h : 2 ∣ j <;> simp [h]
    | monomial i c =>
        rw [show sqHom (Polynomial.monomial i c) = Polynomial.C c * q ^ (2 * i) by
          simp only [sqHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul]]
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
        by_cases h : 2 ∣ j
        · obtain ⟨r, rfl⟩ := h
          have h2r : 2 ∣ 2 * r := dvd_mul_right 2 r
          rw [if_pos h2r, Nat.mul_div_cancel_left r (by omega)]
          by_cases hir : i = r
          · subst hir; simp
          · have h2ne : 2 * r ≠ 2 * i := by omega
            simp [hir, h2ne]
        · have h2ne : j ≠ 2 * i := fun heq => h ⟨i, heq⟩
          simp [h, h2ne]
  have hprod : (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) * (1 - q ^ (2 * k - 1)) ^ 2) =
      ∑ k ∈ Finset.range (2 * N + 1),
        (-1 : Polynomial ℤ) ^ (if N ≤ k then k - N else N - k) *
          q ^ (if N ≤ k then (k - N) ^ 2 else (N - k) ^ 2) *
            sqHom (qFact N * qBinom (2 * N) k) := by
    have hqN : sqHom (qFact N) = ∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) := by
      unfold qFact
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ => by rw [map_sub, map_one, hsqX]
    rw [Finset.prod_mul_distrib, ← hqN, hcan, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  have hpoly : Polynomial.coeff
      (∏ k ∈ Finset.Icc 1 N, (1 - q ^ (2 * k)) * (1 - q ^ (2 * k - 1)) ^ 2) d =
      PowerSeries.coeff d theta4Series := by
    rw [hprod, Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.range (2 * N + 1),
        let r : ℕ := if N ≤ k then k - N else N - k
        Polynomial.coeff ((-1 : Polynomial ℤ) ^ r * q ^ (r ^ 2) *
            sqHom (qFact N * qBinom (2 * N) k)) d =
          if r ^ 2 = d then (-1 : ℤ) ^ r else 0 := by
      intro k hk
      have hk2 : k ≤ 2 * N := by simp at hk; omega
      set r : ℕ := if N ≤ k then k - N else N - k
      have hrN : r ≤ N := by dsimp [r]; split_ifs <;> omega
      have hsym : qBinom (2 * N) k = qBinom (2 * N) (N + r) := by
        dsimp [r]
        by_cases h : N ≤ k
        · rw [if_pos h, Nat.add_sub_of_le h]
        · rw [if_neg h, ← qBinom_symm (2 * N) k hk2, show 2 * N - k = N + (N - k) by omega]
      dsimp only
      change Polynomial.coeff ((-1 : Polynomial ℤ) ^ r * q ^ (r ^ 2) *
          sqHom (qFact N * qBinom (2 * N) k)) d =
        if r ^ 2 = d then (-1 : ℤ) ^ r else 0
      rw [hsym, mul_assoc, show (-1 : Polynomial ℤ) ^ r = Polynomial.C ((-1 : ℤ) ^ r) by simp,
        Polynomial.coeff_C_mul, mul_comm (q ^ (r ^ 2)), Polynomial.coeff_mul_X_pow']
      by_cases hle : r ^ 2 ≤ d
      · rw [if_pos hle, hsq_coeff]
        by_cases h2 : 2 ∣ d - r ^ 2
        · rw [if_pos h2]
          have hbound : (d - r ^ 2) / 2 ≤ N - r := by
            obtain ⟨t, ht⟩ := h2
            rw [ht, Nat.mul_div_cancel_left t (by omega)]
            have : 2 * r ≤ r ^ 2 + 1 := by nlinarith [sq_nonneg (r - 1 : ℤ)]
            omega
          rw [qFact_mul_qBinom_stabilize N r _ hrN hbound, Polynomial.coeff_one]
          by_cases hz : (d - r ^ 2) / 2 = 0
          · obtain ⟨t, ht⟩ := h2
            have ht0 : t = 0 := by rw [ht, Nat.mul_div_cancel_left t (by omega)] at hz; exact hz
            have heq : r ^ 2 = d := by omega
            simp [heq]
          · have hne : r ^ 2 ≠ d := by intro heq; apply hz; simp [heq]
            simp [hz, hne]
        · have hne : r ^ 2 ≠ d := fun heq => h2 (by simp [heq])
          simp [h2, hne]
      · have hne : r ^ 2 ≠ d := by omega
        simp [hle, hne]
    have hterm' : ∀ k ∈ Finset.range (2 * N + 1),
        Polynomial.coeff ((-1 : Polynomial ℤ) ^ (if N ≤ k then k - N else N - k) *
          q ^ (if N ≤ k then (k - N) ^ 2 else (N - k) ^ 2) *
          sqHom (qFact N * qBinom (2 * N) k)) d =
        if (if N ≤ k then k - N else N - k) ^ 2 = d then
          (-1 : ℤ) ^ (if N ≤ k then k - N else N - k) else 0 := by
      intro k hk
      have h := hterm k hk
      dsimp only at h
      rwa [show (if N ≤ k then (k - N) ^ 2 else (N - k) ^ 2) =
        (if N ≤ k then k - N else N - k) ^ 2 by split_ifs <;> rfl]
    rw [Finset.sum_congr rfl hterm', theta4Series, PowerSeries.coeff_mk]
    by_cases hd0 : d = 0
    · subst hd0
      have hNmem : N ∈ Finset.range (2 * N + 1) := by simp; omega
      rw [if_pos rfl, Finset.sum_eq_single N ?_ (fun h => absurd hNmem h)]
      · simp
      · intro k _ hk
        have hr0 : (if N ≤ k then k - N else N - k) ^ 2 ≠ 0 := by
          have : (if N ≤ k then k - N else N - k) ≠ 0 := by split_ifs <;> omega
          exact pow_ne_zero 2 this
        rw [if_neg hr0]
    · rw [if_neg hd0]
      have hpart : Finset.range (2 * N + 1) =
          insert N ((Finset.Icc 1 N).image (fun r => N + r) ∪
            (Finset.Icc 1 N).image (fun r => N - r)) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_Icc]
        constructor
        · intro hk
          by_cases h0 : k = N
          · exact Or.inl h0
          · refine Or.inr ?_
            by_cases h1 : N < k
            · exact Or.inl ⟨k - N, ⟨by omega, by omega⟩, by omega⟩
            · exact Or.inr ⟨N - k, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
      have hNnot : N ∉ (Finset.Icc 1 N).image (fun r => N + r) ∪
          (Finset.Icc 1 N).image (fun r => N - r) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists]
        exact ⟨fun r _ => by omega, fun r _ => by omega⟩
      have hdj : Disjoint ((Finset.Icc 1 N).image (fun r => N + r))
          ((Finset.Icc 1 N).image (fun r => N - r)) := by
        rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_Icc]
        rintro _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, heq⟩; omega
      rw [hpart, Finset.sum_insert hNnot, Finset.sum_union hdj,
        Finset.sum_image (fun a _ b _ h => by omega),
        Finset.sum_image (fun a ha b hb h => by simp at ha hb; omega)]
      rw [show (if (if N ≤ N then N - N else N - N) ^ 2 = d then
          (-1 : ℤ) ^ (if N ≤ N then N - N else N - N) else 0) = 0 by
        simp [Ne.symm hd0], zero_add]
      have hs1 : ∀ r ∈ Finset.Icc 1 N,
          (if (if N ≤ N + r then N + r - N else N - (N + r)) ^ 2 = d then
            (-1 : ℤ) ^ (if N ≤ N + r then N + r - N else N - (N + r)) else 0) =
          if r ^ 2 = d then (-1 : ℤ) ^ r else 0 := fun r _ => by simp
      have hs2 : ∀ r ∈ Finset.Icc 1 N,
          (if (if N ≤ N - r then N - r - N else N - (N - r)) ^ 2 = d then
            (-1 : ℤ) ^ (if N ≤ N - r then N - r - N else N - (N - r)) else 0) =
          if r ^ 2 = d then (-1 : ℤ) ^ r else 0 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hlt : ¬(N ≤ N - r) := by omega
        have hsub : N - (N - r) = r := by omega
        simp only [hlt, ↓reduceIte, hsub]
      rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2, ← Finset.sum_add_distrib]
      have h2m : ∀ r ∈ Finset.Icc 1 N,
          (if r ^ 2 = d then (-1 : ℤ) ^ r else 0) + (if r ^ 2 = d then (-1 : ℤ) ^ r else 0) =
          if r ^ 2 = d then 2 * (-1 : ℤ) ^ r else 0 := fun r _ => by
        by_cases h : r ^ 2 = d <;> simp [h, two_mul]
      rw [Finset.sum_congr rfl h2m]
      by_cases hNd : N ≤ d
      · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNd) fun r hr hnr => ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hr hnr
        have hrN : N + 1 ≤ r := hnr hr.1
        rw [if_neg (by nlinarith)]
      · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : d ≤ N))
          fun r hr hnr => ?_).symm
        simp only [Finset.mem_Icc, not_and, not_le] at hr hnr
        have hrd : d + 1 ≤ r := hnr hr.1
        rw [if_neg (by nlinarith)]
  rw [← hpoly, ← poly_to_ps_coeff]
  congr 1
  rw [coe_poly_prod]
  exact Finset.prod_congr rfl fun k _ => by
    simp [q, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]

/-! ## Section 5: Logarithmic derivatives, log-exp equivalence, and OEIS A363574 / A363568 -/

private noncomputable def logDerivSeries (P : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.X * PowerSeries.derivative ℤ P * PowerSeries.invOfUnit P 1

private lemma logDerivSeries_mul (P Q : PowerSeries ℤ)
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1) :
    logDerivSeries (P * Q) = logDerivSeries P + logDerivSeries Q := by
  have hPQ : PowerSeries.constantCoeff (P * Q) = 1 := by simp [hP, hQ]
  have huP := PowerSeries.mul_invOfUnit P 1 (by simpa using hP)
  have huQ := PowerSeries.mul_invOfUnit Q 1 (by simpa using hQ)
  have huPQ := PowerSeries.mul_invOfUnit (P * Q) 1 (by simpa using hPQ)
  have hinv : PowerSeries.invOfUnit (P * Q) 1 =
      PowerSeries.invOfUnit P 1 * PowerSeries.invOfUnit Q 1 := by
    calc
      PowerSeries.invOfUnit (P * Q) 1
          = PowerSeries.invOfUnit (P * Q) 1 * ((P * PowerSeries.invOfUnit P 1) *
              (Q * PowerSeries.invOfUnit Q 1)) := by rw [huP, huQ, mul_one, mul_one]
      _ = ((P * Q) * PowerSeries.invOfUnit (P * Q) 1) *
            (PowerSeries.invOfUnit P 1 * PowerSeries.invOfUnit Q 1) := by ring
      _ = PowerSeries.invOfUnit P 1 * PowerSeries.invOfUnit Q 1 := by rw [huPQ, one_mul]
  unfold logDerivSeries
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hinv]
  calc
    PowerSeries.X * (P * PowerSeries.derivative ℤ Q + Q * PowerSeries.derivative ℤ P) *
        (PowerSeries.invOfUnit P 1 * PowerSeries.invOfUnit Q 1)
        = (Q * PowerSeries.invOfUnit Q 1) *
            (PowerSeries.X * PowerSeries.derivative ℤ P * PowerSeries.invOfUnit P 1) +
          (P * PowerSeries.invOfUnit P 1) *
            (PowerSeries.X * PowerSeries.derivative ℤ Q * PowerSeries.invOfUnit Q 1) := by ring
    _ = _ := by rw [huQ, huP, one_mul, one_mul]

private lemma logDerivSeries_prod (s : Finset ℕ) (f : ℕ → PowerSeries ℤ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    logDerivSeries (∏ i ∈ s, f i) = ∑ i ∈ s, logDerivSeries (f i) := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp [logDerivSeries]
  · intro a t hat ih hf
    have ha : PowerSeries.constantCoeff (f a) = 1 := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, PowerSeries.constantCoeff (f i) = 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : PowerSeries.constantCoeff (∏ i ∈ t, f i) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one ht
    rw [Finset.prod_insert hat, Finset.sum_insert hat, logDerivSeries_mul _ _ ha hpt, ih ht]

private lemma logDerivSeries_pow (P : PowerSeries ℤ) (hP : PowerSeries.constantCoeff P = 1)
    (m : ℕ) : logDerivSeries (P ^ m) = (m : PowerSeries ℤ) * logDerivSeries P := by
  induction m with
  | zero => simp [logDerivSeries]
  | succ k ih =>
      have hPk : PowerSeries.constantCoeff (P ^ k) = 1 := by simp [hP]
      rw [pow_succ, logDerivSeries_mul _ _ hPk hP, ih]
      push_cast; ring

private lemma logDerivSeries_congr_mod {M : ℤ} {P Q : PowerSeries ℤ}
    (hP : PowerSeries.constantCoeff P = 1) (hQ : PowerSeries.constantCoeff Q = 1)
    (h : SeriesModEq M P Q) : SeriesModEq M (logDerivSeries P) (logDerivSeries Q) := by
  have hderiv : SeriesModEq M (PowerSeries.X * PowerSeries.derivative ℤ P)
      (PowerSeries.X * PowerSeries.derivative ℤ Q) := by
    intro d
    cases d with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
        exact (h (k + 1)).mul_right _
  have hinv : SeriesModEq M (PowerSeries.invOfUnit P 1) (PowerSeries.invOfUnit Q 1) := by
    have huP := PowerSeries.mul_invOfUnit P 1 (by simpa using hP)
    have huQ := PowerSeries.mul_invOfUnit Q 1 (by simpa using hQ)
    have h1 := seriesModEq_mul (seriesModEq_refl M (PowerSeries.invOfUnit P 1))
      (seriesModEq_mul h (seriesModEq_refl M (PowerSeries.invOfUnit Q 1)))
    rw [huQ, mul_one, ← mul_assoc, mul_comm (PowerSeries.invOfUnit P 1) P, huP, one_mul] at h1
    exact seriesModEq_symm h1
  exact seriesModEq_mul hderiv hinv

private lemma logDerivSeries_congr_trunc {P Q : PowerSeries ℤ} {N : ℕ}
    (h : ∀ i : ℕ, i ≤ N → PowerSeries.coeff i P = PowerSeries.coeff i Q) :
    ∀ d : ℕ, d ≤ N →
      PowerSeries.coeff d (logDerivSeries P) = PowerSeries.coeff d (logDerivSeries Q) := by
  intro d hd
  unfold logDerivSeries
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 : PowerSeries.coeff p.1 (PowerSeries.X * PowerSeries.derivative ℤ P) =
      PowerSeries.coeff p.1 (PowerSeries.X * PowerSeries.derivative ℤ Q) := by
    cases h1p : p.1 with
    | zero => simp
    | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, h (k + 1) (by omega)]
  have h2 := coeff_invOfUnit_congr h p.2 (by omega)
  rw [h1, h2]

private lemma logDerivSeries_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (logDerivSeries (1 - PowerSeries.X ^ k)) =
      if k ∣ n then -(k : ℤ) else 0 := by
  have hk0 : k ≠ 0 := by omega
  have h1c : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) = 1 := by
    simp [map_pow, PowerSeries.constantCoeff_X, hk0]
  let G : PowerSeries ℤ := PowerSeries.mk fun d => if k ∣ d then 1 else 0
  have hinv : PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1 = G := by
    have hu := PowerSeries.invOfUnit_mul (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1
      (by simpa using h1c)
    suffices hG : (1 - PowerSeries.X ^ k) * G = 1 by
      calc
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1
            = PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1 * ((1 - PowerSeries.X ^ k) * G) := by
              rw [hG, mul_one]
        _ = G := by rw [← mul_assoc, hu, one_mul]
    ext d
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [G, PowerSeries.coeff_mk]
    by_cases hd0 : d = 0
    · subst hd0; simp [hk0]
    · rw [if_neg hd0]
      by_cases hle : k ≤ d
      · rw [if_pos hle]
        have hiff : k ∣ d - k ↔ k ∣ d := Nat.dvd_sub_iff_left hle (dvd_refl k)
        by_cases hkd : k ∣ d <;> simp [hkd, hiff]
      · have hnd : ¬(k ∣ d) := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h)
        simp [hle, hnd]
  have hder : PowerSeries.X * PowerSeries.derivative ℤ (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) =
      PowerSeries.C (-(k : ℤ)) * PowerSeries.X ^ k := by
    ext d
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    cases d with
    | zero => simp [hk0.symm]
    | succ j =>
        rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.derivative_one, zero_sub, map_neg,
          PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow]
        by_cases h : j + 1 = k
        · subst h; simp [mul_comm]
        · simp [h]
  unfold logDerivSeries
  rw [hder, hinv, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hle : k ≤ n
  · rw [if_pos hle]
    have hiff : k ∣ n - k ↔ k ∣ n := Nat.dvd_sub_iff_left hle (dvd_refl k)
    simp only [G, PowerSeries.coeff_mk, hiff]
    by_cases hkn : k ∣ n <;> simp [hkn]
  · have hnd : ¬(k ∣ n) := fun h => hle (Nat.le_of_dvd (by omega) h)
    simp [hle, hnd]

private lemma stretchSeries_mul_hom (s : ℕ) (hs : 1 ≤ s) (P Q : PowerSeries ℤ) :
    stretchSeries s (P * Q) = stretchSeries s P * stretchSeries s Q := by
  ext d
  simp only [stretchSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases h : s ∣ d
  · obtain ⟨r, rfl⟩ := h
    rw [if_pos ⟨r, rfl⟩, Nat.mul_div_cancel_left r (by omega)]
    symm
    trans ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (s * r)).filter (fun p => s ∣ p.1 ∧ s ∣ p.2),
        (if s ∣ p.1 then PowerSeries.coeff (p.1 / s) P else 0) *
          (if s ∣ p.2 then PowerSeries.coeff (p.2 / s) Q else 0)
    · refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnp => ?_).symm
      rw [Finset.mem_filter] at hnp
      by_cases h1 : s ∣ p.1
      · have h2 : ¬(s ∣ p.2) := fun h2 => hnp ⟨by simp_all, h1, h2⟩
        simp [h2]
      · simp [h1]
    · refine Finset.sum_bij (fun p _ => (p.1 / s, p.2 / s)) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        rw [Finset.mem_filter] at hp
        have hpa := Finset.HasAntidiagonal.mem_antidiagonal.mp hp.1
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        obtain ⟨u, rfl⟩ := hp.2.1
        obtain ⟨v, rfl⟩ := hp.2.2
        rw [Nat.mul_div_cancel_left u (by omega), Nat.mul_div_cancel_left v (by omega)]
        exact mul_left_cancel₀ (by omega : s ≠ 0) (by linarith)
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Finset.mem_filter, Prod.mk.injEq] at h₁ h₂ heq
        obtain ⟨u₁, rfl⟩ := h₁.2.1; obtain ⟨v₁, rfl⟩ := h₁.2.2
        obtain ⟨u₂, rfl⟩ := h₂.2.1; obtain ⟨v₂, rfl⟩ := h₂.2.2
        simp only [Nat.mul_div_cancel_left _ (by omega : 0 < s)] at heq
        ext <;> simp [heq.1, heq.2]
      · rintro ⟨u, v⟩ huv
        replace huv := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        refine ⟨(s * u, s * v), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by rw [← mul_add, huv], dvd_mul_right s u, dvd_mul_right s v⟩
        · simp [Nat.mul_div_cancel_left _ (by omega : 0 < s)]
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter] at hp
        simp [hp.2.1, hp.2.2]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : s ∣ p.1
    · have h2 : ¬(s ∣ p.2) := fun h2 => h (hp ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

private lemma stretchSeries_X_pow (s k : ℕ) (hs : 1 ≤ s) :
    stretchSeries s ((PowerSeries.X : PowerSeries ℤ) ^ k) = PowerSeries.X ^ (s * k) := by
  ext d
  simp only [stretchSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases h : s ∣ d
  · obtain ⟨r, rfl⟩ := h
    rw [if_pos ⟨r, rfl⟩, Nat.mul_div_cancel_left r (by omega)]
    have hiff : r = k ↔ s * r = s * k :=
      ⟨fun hr => by rw [hr], fun hsr => mul_left_cancel₀ (by omega : s ≠ 0) hsr⟩
    by_cases hrk : r = k
    · simp [hrk]
    · have hne : s * r ≠ s * k := mt hiff.mpr hrk
      simp [hrk, hne]
  · have hne : d ≠ s * k := fun heq => h ⟨k, heq⟩
    simp [h, hne]

private lemma logDeriv_stretch2_jacobiCube (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (logDerivSeries (stretchSeries 2 jacobiCube)) =
      if 2 ∣ n then -6 * (ArithmeticFunction.sigma 1 (n / 2) : ℤ) else 0 := by
  let N : ℕ := n + 1
  let P : PowerSeries ℤ := ∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) ^ 3
  have htrunc : ∀ i : ℕ, i ≤ n →
      PowerSeries.coeff i (stretchSeries 2 jacobiCube) = PowerSeries.coeff i P := by
    intro i hi
    have hP : P = stretchSeries 2
        (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) ^ 3) := by
      have hhom : ∀ s : Finset ℕ, ∀ f : ℕ → PowerSeries ℤ,
          stretchSeries 2 (∏ k ∈ s, f k) = ∏ k ∈ s, stretchSeries 2 (f k) := by
        intro s f
        refine Finset.induction_on s ?_ ?_
        · ext d
          simp only [Finset.prod_empty, stretchSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
          by_cases hd0 : d = 0
          · subst hd0; simp
          · by_cases h2 : 2 ∣ d
            · have : d / 2 ≠ 0 := by obtain ⟨r, rfl⟩ := h2; omega
              simp [hd0, h2, this]
            · simp [hd0, h2]
        · intro a t hat ih
          rw [Finset.prod_insert hat, Finset.prod_insert hat,
            stretchSeries_mul_hom 2 (by omega), ih]
      rw [hhom]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hsub : stretchSeries 2 (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) =
          1 - PowerSeries.X ^ (2 * k) := by
        rw [← stretchSeries_X_pow 2 k (by omega)]
        ext d
        simp only [stretchSeries, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one]
        by_cases hd0 : d = 0
        · subst hd0; simp
        · by_cases h2 : 2 ∣ d
          · have hq0 : d / 2 ≠ 0 := by obtain ⟨r, rfl⟩ := h2; omega
            simp [h2, hd0, hq0]
          · simp [h2, hd0]
      simp [pow_succ, pow_zero, stretchSeries_mul_hom 2 (by omega), hsub]
    rw [hP]
    simp only [stretchSeries, PowerSeries.coeff_mk]
    by_cases h2 : 2 ∣ i
    · rw [if_pos h2, if_pos h2, jacobi_cube_product_identity N (i / 2) (by omega)]
    · simp [h2]
  rw [logDerivSeries_congr_trunc htrunc n le_rfl]
  have hfc : ∀ k ∈ Finset.Icc 1 N,
      PowerSeries.constantCoeff ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) ^ 3) = 1 := by
    intro k hk
    have hk0 : 2 * k ≠ 0 := by simp at hk; omega
    simp [map_pow, PowerSeries.constantCoeff_X, hk0]
  rw [logDerivSeries_prod (Finset.Icc 1 N) _ hfc, map_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      PowerSeries.coeff n (logDerivSeries ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) ^ 3)) =
        if 2 * k ∣ n then -6 * (k : ℤ) else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1c : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) = 1 := by
      simp [map_pow, PowerSeries.constantCoeff_X, show 2 * k ≠ 0 by omega]
    rw [logDerivSeries_pow _ h1c 3,
      show ((3 : ℕ) : PowerSeries ℤ) = PowerSeries.C 3 by simp, PowerSeries.coeff_C_mul,
      logDerivSeries_one_sub_X_pow (2 * k) (by omega) n hn]
    by_cases h : 2 * k ∣ n
    · rw [if_pos h, if_pos h]; push_cast; ring
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm1 : 1 ≤ m := by omega
    rw [if_pos ⟨m, rfl⟩, Nat.mul_div_cancel_left m (by omega),
      ArithmeticFunction.sigma_one_apply]
    have hiff : ∀ k : ℕ, 2 * k ∣ 2 * m ↔ k ∣ m := fun k => mul_dvd_mul_iff_left (by omega)
    simp_rw [hiff, ← Finset.sum_filter, ← Finset.mul_sum]
    have hfilt : (Finset.Icc 1 N).filter (· ∣ m) = m.divisors := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm1, ?_⟩, h.1⟩⟩
      have := Nat.le_of_dvd hm1 h.1
      omega
    rw [hfilt, Nat.cast_sum]
  · rw [if_neg h2]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (fun h => h2 (dvd_trans (dvd_mul_right 2 k) h))]

private lemma logDeriv_one_add_two_mod_four (S : PowerSeries ℤ)
    (hS : PowerSeries.constantCoeff S = 0) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (logDerivSeries (1 + 2 * S)) ≡
      2 * (n : ℤ) * PowerSeries.coeff n S [ZMOD 4] := by
  have h1c : PowerSeries.constantCoeff (1 + 2 * S) = 1 := by simp [hS]
  have hinv : SeriesModEq 2 (PowerSeries.invOfUnit (1 + 2 * S) 1) 1 := by
    have h8 := inv_one_sub_two_mod_eight (-S) (by simp [hS])
    rw [show 1 - 2 * -S = 1 + 2 * S by ring] at h8
    refine seriesModEq_trans (seriesModEq_of_dvd (by norm_num : (2 : ℤ) ∣ 8) h8) ?_
    intro d
    rw [Int.modEq_iff_dvd]
    have halg : (1 : PowerSeries ℤ) - (1 + 2 * -S + 4 * (-S) ^ 2) =
        PowerSeries.C 2 * (S - 2 * S ^ 2) := by
      rw [show PowerSeries.C (2 : ℤ) = 2 by simp]; ring
    rw [← map_sub, halg, PowerSeries.coeff_C_mul]
    exact dvd_mul_right 2 _
  have hder : PowerSeries.X * PowerSeries.derivative ℤ (1 + 2 * S) =
      2 * (PowerSeries.X * PowerSeries.derivative ℤ S) := by
    rw [map_add, PowerSeries.derivative_one, zero_add, two_mul S, map_add]
    ring
  have hmod : SeriesModEq 4 (logDerivSeries (1 + 2 * S))
      (2 * (PowerSeries.X * PowerSeries.derivative ℤ S)) := by
    unfold logDerivSeries
    rw [hder, mul_assoc]
    simpa [mul_one] using seriesModEq_const_mul 2
      (seriesModEq_mul (seriesModEq_refl 2 (PowerSeries.X * PowerSeries.derivative ℤ S)) hinv)
  refine (hmod n).trans (modEq_of_eq ?_)
  cases n with
  | zero => omega
  | succ k =>
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring

private lemma logDeriv_modFourRemainder_add (H : PowerSeries ℤ)
    (hH : PowerSeries.constantCoeff H = 0) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (logDerivSeries (modFourRemainder + 2 * H)) ≡
      (if Odd n ∧ IsSquare n then 2 else 0) + 2 * (n : ℤ) * PowerSeries.coeff n H [ZMOD 4] := by
  let Q1 : PowerSeries ℤ :=
    PowerSeries.mk fun d => ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then (1 : ℤ) else 0
  let P4 : PowerSeries ℤ :=
    PowerSeries.mk fun d => ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0
  let S : PowerSeries ℤ := Q1 + P4 + H
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    have hH0 : PowerSeries.coeff 0 H = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hH
    simp [S, Q1, P4, hH]
  have hrew : modFourRemainder + 2 * H = 1 + 2 * S := by
    simp only [modFourRemainder, S, Q1, P4]; ring
  rw [hrew]
  refine (logDeriv_one_add_two_mod_four S hS0 n hn).trans ?_
  simp only [S, map_add, mul_add]
  refine Int.ModEq.add_right _ ?_
  have hP4 : 2 * (n : ℤ) * PowerSeries.coeff n P4 ≡ 0 [ZMOD 4] := by
    rw [Int.modEq_zero_iff_dvd]
    by_cases h2 : 2 ∣ n
    · obtain ⟨t, rfl⟩ := h2
      exact ⟨(t : ℤ) * PowerSeries.coeff (2 * t) P4, by push_cast; ring⟩
    · have hz : PowerSeries.coeff n P4 = 0 := by
        simp only [P4, PowerSeries.coeff_mk]
        exact Finset.sum_eq_zero fun m _ =>
          if_neg (fun heq => h2 ⟨m * (m + 1), by linarith⟩)
      simp [hz]
  have hQ1 : 2 * (n : ℤ) * PowerSeries.coeff n Q1 ≡
      (if Odd n ∧ IsSquare n then 2 else 0) [ZMOD 4] := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | hodd
    · have hnot : ¬Odd (t + t) := Nat.not_odd_iff_even.mpr ⟨t, rfl⟩
      simp only [hnot, false_and, ↓reduceIte, Int.modEq_zero_iff_dvd]
      exact ⟨(t : ℤ) * PowerSeries.coeff (t + t) Q1, by push_cast; ring⟩
    · by_cases hsq : IsSquare n
      · rw [if_pos ⟨hodd, hsq⟩]
        obtain ⟨k, rfl⟩ := hsq
        have hk1 : 1 ≤ k := by nlinarith
        have hkn : k ≤ k * k := Nat.le_mul_self k
        have hcQ : PowerSeries.coeff (k * k) Q1 = 1 := by
          simp only [Q1, PowerSeries.coeff_mk]
          rw [Finset.sum_eq_single k ?_ (fun h => absurd (Finset.mem_Icc.mpr ⟨hk1, hkn⟩) h),
            if_pos (sq k)]
          intro j _ hj
          exact if_neg (fun heq => hj (by nlinarith))
        rw [hcQ, mul_one, Int.modEq_iff_dvd]
        obtain ⟨r, hr⟩ := hodd
        exact ⟨-(r : ℤ), by rw [hr]; push_cast; ring⟩
      · rw [if_neg (fun h => hsq h.2)]
        have hcQ : PowerSeries.coeff n Q1 = 0 := by
          simp only [Q1, PowerSeries.coeff_mk]
          exact Finset.sum_eq_zero fun k _ => if_neg (fun heq => hsq ⟨k, by rw [← heq, sq]⟩)
        simp [hcQ]
  simpa using hQ1.add hP4

private lemma deformation_logDeriv_mod_four (H A : PowerSeries ℤ)
    (hH : PowerSeries.constantCoeff H = 0)
    (hsol : SatisfiesBilateralEq (theta4Series + 4 * H) A) (n : ℕ) (hn : 1 ≤ n) :
    logDerivCoeff A n ≡
      (if Odd n ∧ IsSquare n then 2 else 0) +
        (if 2 ∣ n then 2 * (ArithmeticFunction.sigma 1 (n / 2) : ℤ) else 0) +
        2 * (n : ℤ) * PowerSeries.coeff n H [ZMOD 4] := by
  have hF0 : PowerSeries.constantCoeff (theta4Series + 4 * H) = 1 := by
    simp [theta4_even_coeffs.1, hH]
  have hA0 : PowerSeries.constantCoeff A = 1 := constantCoeff_eq_one_of_satisfies hF0 hsol
  have hJ0 : PowerSeries.constantCoeff (stretchSeries 2 jacobiCube) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [stretchSeries, jacobiCube]
  have hR0 : PowerSeries.constantCoeff (modFourRemainder + 2 * H) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    have hH0 : PowerSeries.coeff 0 H = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hH
    simp [modFourRemainder, hH]
  have hmc := (deformation_master_congruences H A hH hsol).2
  have hld := logDerivSeries_congr_mod (by simp [hA0, hJ0]) hR0 hmc n
  rw [logDerivSeries_mul A (stretchSeries 2 jacobiCube) hA0 hJ0, map_add,
    logDeriv_stretch2_jacobiCube n hn] at hld
  have hR := logDeriv_modFourRemainder_add H hH n hn
  have hcomb := hld.trans hR
  change PowerSeries.coeff n (logDerivSeries A) ≡ _ [ZMOD 4]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2] at hcomb ⊢
    set s := (ArithmeticFunction.sigma 1 (n / 2) : ℤ)
    rw [Int.modEq_iff_dvd] at hcomb ⊢
    obtain ⟨t, ht⟩ := hcomb
    exact ⟨t - s, by linarith⟩
  · rw [if_neg h2, add_zero] at hcomb ⊢
    simpa [add_zero] using hcomb

private lemma sigma_one_odd_iff (m : ℕ) (hm : 1 ≤ m) :
    Odd (ArithmeticFunction.sigma 1 m) ↔ IsSquareOrTwiceSquare m := by
  -- Use multiplicativity of `sigma 1` over prime-power factorization `m = ∏ p^e`.
  have hpp : ∀ (p e : ℕ), p.Prime →
      (Odd (ArithmeticFunction.sigma 1 (p ^ e)) ↔ p = 2 ∨ Even e) := by
    intro p e hp
    have hsig : ArithmeticFunction.sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
      simp [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp]
    rw [hsig]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [true_or, iff_true]
      rw [Finset.sum_range_succ', pow_zero]
      refine Even.add_one ?_
      rw [even_iff_two_dvd]
      exact Finset.dvd_sum fun i _ => dvd_pow_self 2 (Nat.succ_ne_zero i)
    · simp only [hp2, false_or]
      have hpodd : Odd p := hp.odd_of_ne_two hp2
      have hmod : (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
        clear hsig
        induction e with
        | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
        | succ k ih =>
            have hpk : (p ^ (k + 1)) % 2 = 1 := Nat.odd_iff.mp hpodd.pow
            rw [Finset.sum_range_succ, Nat.add_mod, ih, hpk]; omega
      rw [Nat.odd_iff, hmod, Nat.even_iff]
      omega
  have hodd_prod : ∀ (s : Finset ℕ) (g : ℕ → ℕ),
      Odd (∏ p ∈ s, g p) ↔ ∀ p ∈ s, Odd (g p) := by
    intro s g
    refine Finset.induction_on s (by simp) ?_
    intro a t hat ih
    rw [Finset.prod_insert hat, Nat.odd_mul, ih, Finset.forall_mem_insert]
  have hmult : ArithmeticFunction.sigma 1 m =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ m.factorization p) :=
    ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ (by omega)
  rw [hmult, hodd_prod]
  have hiff : (∀ p ∈ m.primeFactors, Odd (ArithmeticFunction.sigma 1 (p ^ m.factorization p))) ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → Even (m.factorization p) := by
    constructor
    · intro h p hp hp2
      by_cases hpm : p ∈ m.primeFactors
      · exact ((hpp p (m.factorization p) hp).mp (h p hpm)).resolve_left hp2
      · have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpm
        simp [hz]
    · intro h p hpm
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      rw [hpp p (m.factorization p) hp]
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr (h p hp hp2)
  rw [hiff]
  constructor
  · intro hev
    let e2 := m.factorization 2
    let k : ℕ := 2 ^ (e2 / 2) *
      ∏ p ∈ m.primeFactors.erase 2, p ^ (m.factorization p / 2)
    have hm_fac : m = 2 ^ e2 * ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p := by
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      conv_lhs => rw [← hprod]
      rw [Finsupp.prod, Nat.support_factorization]
      by_cases h2 : 2 ∈ m.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h2]
      · have he20 : e2 = 0 := Finsupp.notMem_support_iff.mp h2
        rw [he20, pow_zero, one_mul, Finset.erase_eq_of_notMem h2]
    have hodd_sq : (∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p) =
        (∏ p ∈ m.primeFactors.erase 2, p ^ (m.factorization p / 2)) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Finset.mem_erase] at hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp.2
      rw [← pow_mul, mul_comm, Nat.mul_div_cancel' (hev p hp' hp.1).two_dvd]
    have hk1 : 1 ≤ k := by
      refine Nat.mul_pos (pow_pos (by omega) _) (Finset.prod_pos fun p hp => ?_)
      exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos _
    rcases Nat.even_or_odd e2 with he2 | ho2
    · refine Or.inl ⟨k, hk1, ?_⟩
      have h2e : e2 = 2 * (e2 / 2) := (Nat.mul_div_cancel' he2.two_dvd).symm
      rw [hm_fac, hodd_sq]
      dsimp only [k]
      rw [mul_pow, ← pow_mul, mul_comm (e2 / 2) 2, ← h2e]
    · refine Or.inr ⟨k, hk1, ?_⟩
      have h2e : e2 = 2 * (e2 / 2) + 1 := by
        obtain ⟨r, hr⟩ := ho2; rw [hr]; omega
      rw [hm_fac, hodd_sq]
      dsimp only [k]
      rw [mul_pow, ← mul_assoc, ← pow_mul, mul_comm (e2 / 2) 2, ← pow_succ', ← h2e]
  · intro hsq p hp hp2
    rcases hsq with ⟨k, hk1, rfl⟩ | ⟨k, hk1, rfl⟩
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨k.factorization p, by ring⟩
    · have hk0 : k ≠ 0 := by omega
      have hf2 : (Nat.factorization 2) p = 0 := by
        exact Nat.factorization_eq_zero_of_not_dvd
          (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      rw [Nat.factorization_mul (by omega) (pow_ne_zero 2 hk0), Finsupp.add_apply,
        hf2, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨k.factorization p, by ring⟩

/-- Exact modulo-4 logarithmic-derivative formula for OEIS A363574: for `A` solving
`SatisfiesTheta4Eq A`, `L_A(2*r + 1) ≡ 2` (if `2*r + 1` is a square) or `0` (otherwise) modulo `4`,
and `L_A(2*m) ≡ 2 * σ_1(m) (mod 4)` for all `m ≥ 1`. -/
theorem logDeriv_mod_four_formula (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    (∀ r : ℕ, logDerivCoeff A (2 * r + 1) ≡
      (if IsSquare (2 * r + 1) then 2 else 0) [ZMOD 4]) ∧
    (∀ m : ℕ, 1 ≤ m → logDerivCoeff A (2 * m) ≡
      2 * (ArithmeticFunction.sigma 1 m : ℤ) [ZMOD 4]) := by
  have hsol : SatisfiesBilateralEq (theta4Series + 4 * 0) A := by
    simpa using (satisfiesTheta4Eq_iff A).mp hA
  refine ⟨fun r => ?_, fun m hm => ?_⟩
  · have h := deformation_logDeriv_mod_four 0 A (map_zero _) hsol (2 * r + 1) (by omega)
    have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
    have hnd : ¬(2 ∣ 2 * r + 1) := by omega
    simpa [hodd, hnd] using h
  · have h := deformation_logDeriv_mod_four 0 A (map_zero _) hsol (2 * m) (by omega)
    have hno : ¬Odd (2 * m) := by rw [Nat.not_odd_iff_even]; exact ⟨m, by ring⟩
    have hd2 : 2 ∣ 2 * m := dvd_mul_right 2 m
    have h20 : (0 : ℕ) < 2 := by omega
    simpa [hno, hd2, Nat.mul_div_cancel_left m h20] using h

private lemma logDerivCoeff_mod_two_and_four (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A)
    (n : ℕ) (hn : 1 ≤ n) :
    logDerivCoeff A n ≡ 0 [ZMOD 2] ∧
      (logDerivCoeff A n ≡ 2 [ZMOD 4] ↔ IsSquareOrTwiceSquare n) := by
  obtain ⟨hodd, heven⟩ := logDeriv_mod_four_formula A hA
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨r, rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have h4 := heven m hm1
    rw [show m + m = 2 * m by ring]
    have h2 : logDerivCoeff A (2 * m) ≡ 0 [ZMOD 2] :=
      (Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) h4).trans
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 _))
    refine ⟨h2, ?_⟩
    have hpar : logDerivCoeff A (2 * m) ≡ 2 [ZMOD 4] ↔ Odd (ArithmeticFunction.sigma 1 m) := by
      constructor
      · intro h
        have hs : (2 : ℤ) * (ArithmeticFunction.sigma 1 m : ℤ) ≡ 2 [ZMOD 4] := h4.symm.trans h
        rw [Int.modEq_iff_dvd] at hs
        obtain ⟨t, ht⟩ := hs
        rw [Nat.odd_iff]
        omega
      · rintro ⟨t, ht⟩
        refine h4.trans ?_
        rw [ht, Int.modEq_iff_dvd]
        exact ⟨-(t : ℤ), by push_cast; ring⟩
    rw [hpar, sigma_one_odd_iff m hm1]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inr ⟨k, hk, rfl⟩
      · exact Or.inl ⟨2 * k, by omega, by ring⟩
    · rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
      · have hk2 : Even k := by
          have : Even (k ^ 2) := ⟨m, by linarith⟩
          exact (Nat.even_pow.mp this).1
        obtain ⟨s, rfl⟩ := hk2
        exact Or.inr ⟨s, by omega, by nlinarith⟩
      · exact Or.inl ⟨k, hk, by omega⟩
  · have h4 := hodd r
    have h2 : logDerivCoeff A (2 * r + 1) ≡ 0 [ZMOD 2] := by
      refine (Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) h4).trans ?_
      by_cases h : IsSquare (2 * r + 1) <;> simp [h, Int.ModEq]
    refine ⟨h2, ?_⟩
    have hsq_iff : IsSquare (2 * r + 1) ↔ IsSquareOrTwiceSquare (2 * r + 1) := by
      constructor
      · rintro ⟨k, hk⟩
        exact Or.inl ⟨k, by nlinarith, by rw [sq, ← hk]⟩
      · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩)
        · exact ⟨k, by rw [hk, sq]⟩
        · omega
    rw [← hsq_iff]
    by_cases h : IsSquare (2 * r + 1)
    · rw [if_pos h] at h4
      exact ⟨fun _ => h, fun _ => h4⟩
    · rw [if_neg h] at h4
      refine ⟨fun h2' => absurd (h4.symm.trans h2') (by norm_num [Int.ModEq]),
        fun hh => absurd hh h⟩

/-! ### Formal Mercator logarithm and formal exponential over `ℚ` -/

private noncomputable def formalLogSeriesQ (B : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ (k - 1) / (k : ℚ) * PowerSeries.coeff n ((B - 1) ^ k)

private lemma derivative_formalLogSeriesQ (B : PowerSeries ℚ)
    (hB : PowerSeries.constantCoeff B = 1) :
    PowerSeries.derivative ℚ (formalLogSeriesQ B) = PowerSeries.derivative ℚ B * B⁻¹ := by
  let U : PowerSeries ℚ := B - 1
  have hU0 : PowerSeries.constantCoeff U = 0 := by simp [U, hB]
  have hBnz : PowerSeries.constantCoeff B ≠ 0 := by simp [hB]
  have hBinv : ∀ d : ℕ, PowerSeries.coeff d B⁻¹ =
      ∑ j ∈ Finset.range (d + 1), (-1 : ℚ) ^ j * PowerSeries.coeff d (U ^ j) := by
    intro d
    have hrew : B = 1 - (-U) := by simp [U]
    have h := geom_inv_pow_coeff (-U) (by simp [hU0]) 1 d (by omega)
    rw [pow_one, ← hrew] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnu : (-U) ^ j = ((-1 : ℚ) ^ j) • U ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow, Algebra.smul_def, map_pow, map_neg, map_one]
    rw [hnu, PowerSeries.coeff_smul, smul_eq_mul, Nat.add_sub_cancel_left, Nat.choose_self,
      Nat.cast_one, one_mul]
  ext d
  rw [PowerSeries.coeff_derivative, formalLogSeriesQ, PowerSeries.coeff_mk,
    if_neg (Nat.succ_ne_zero d), Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.Icc 1 (d + 1),
      (-1 : ℚ) ^ (k - 1) / (k : ℚ) * PowerSeries.coeff (d + 1) (U ^ k) * ((d : ℚ) + 1) =
        (-1 : ℚ) ^ (k - 1) * PowerSeries.coeff d (PowerSeries.derivative ℚ B * U ^ (k - 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hknz : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdU : PowerSeries.derivative ℚ U = PowerSeries.derivative ℚ B := by
      simp [U, map_sub]
    have hdpow : PowerSeries.coeff (d + 1) (U ^ k) * ((d : ℚ) + 1) =
        (k : ℚ) * PowerSeries.coeff d (U ^ (k - 1) * PowerSeries.derivative ℚ B) := by
      have hc := PowerSeries.coeff_derivative (U ^ k) d
      rw [PowerSeries.derivative_pow, hdU,
        show (k : PowerSeries ℚ) * U ^ (k - 1) * PowerSeries.derivative ℚ B =
          PowerSeries.C (k : ℚ) * (U ^ (k - 1) * PowerSeries.derivative ℚ B) by
          rw [map_natCast, mul_assoc],
        PowerSeries.coeff_C_mul] at hc
      exact hc.symm
    rw [mul_assoc, hdpow, mul_comm (U ^ (k - 1))]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hreindex : (∑ k ∈ Finset.Icc 1 (d + 1),
      (-1 : ℚ) ^ (k - 1) * PowerSeries.coeff d (PowerSeries.derivative ℚ B * U ^ (k - 1))) =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : ℚ) ^ j * PowerSeries.coeff d (PowerSeries.derivative ℚ B * U ^ j) :=
    Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => by simp at hk ⊢; omega)
      (fun a ha b hb h => by simp at ha hb; omega)
      (fun j hj => ⟨j + 1, by simp at hj ⊢; omega, by simp⟩)
      (fun _ _ => rfl)
  rw [hreindex, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  calc
    (∑ i ∈ Finset.range (d + 1),
        PowerSeries.coeff i (PowerSeries.derivative ℚ B) * PowerSeries.coeff (d - i) B⁻¹)
        = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            (-1 : ℚ) ^ j *
              (PowerSeries.coeff i (PowerSeries.derivative ℚ B) *
                PowerSeries.coeff (d - i) (U ^ j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hBinv (d - i), Finset.mul_sum]
          have hext : (∑ j ∈ Finset.range (d - i + 1),
              PowerSeries.coeff i (PowerSeries.derivative ℚ B) *
                ((-1 : ℚ) ^ j * PowerSeries.coeff (d - i) (U ^ j))) =
              ∑ j ∈ Finset.range (d + 1),
                PowerSeries.coeff i (PowerSeries.derivative ℚ B) *
                  ((-1 : ℚ) ^ j * PowerSeries.coeff (d - i) (U ^ j)) := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
            simp only [Finset.mem_range, not_lt] at hj
            rw [coeff_pow_eq_zero_of_constantCoeff_zero hU0 hj, mul_zero, mul_zero]
          rw [hext]
          exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma formalLogCoeff_eq_logDerivCoeff (A : PowerSeries ℤ)
    (hA : PowerSeries.constantCoeff A = 1) (n : ℕ) (hn : 1 ≤ n) :
    (logDerivCoeff A n : ℚ) = (n : ℚ) * formalLogCoeff A n := by
  let B : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) A
  have hB : PowerSeries.constantCoeff B = 1 := by simp [B, constantCoeff_map_int, hA]
  cases n with
  | zero => omega
  | succ m =>
      have hd := congr_arg (PowerSeries.coeff m) (derivative_formalLogSeriesQ B hB)
      rw [PowerSeries.coeff_derivative, formalLogSeriesQ, PowerSeries.coeff_mk,
        if_neg (Nat.succ_ne_zero m)] at hd
      have hfl : formalLogCoeff A (m + 1) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (-1 : ℚ) ^ (k - 1) / (k : ℚ) * PowerSeries.coeff (m + 1) ((B - 1) ^ k) := rfl
      have hder_map : PowerSeries.derivative ℚ B =
          PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.derivative ℤ A) := by
        ext j
        simp [B, PowerSeries.coeff_derivative]
      rw [← hfl, mul_comm, hder_map, inv_map_int_of_one A hA, ← map_mul] at hd
      rw [show ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 by push_cast; ring, hd]
      unfold logDerivCoeff
      rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map, Int.coe_castRingHom]

private lemma formalExpQ_constantCoeff (L : PowerSeries ℚ) :
    PowerSeries.constantCoeff (formalExpQ L) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [formalExpQ]

private lemma derivative_formalExpQ (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) :
    PowerSeries.derivative ℚ (formalExpQ L) = formalExpQ L * PowerSeries.derivative ℚ L := by
  ext d
  rw [PowerSeries.coeff_derivative, formalExpQ, PowerSeries.coeff_mk,
    Finset.sum_range_succ', pow_zero, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero d),
    mul_zero, add_zero, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      1 / ((k + 1).factorial : ℚ) * PowerSeries.coeff (d + 1) (L ^ (k + 1)) * ((d : ℚ) + 1) =
        1 / (k.factorial : ℚ) * PowerSeries.coeff d (L ^ k * PowerSeries.derivative ℚ L) := by
    intro k _
    have h1 : PowerSeries.coeff (d + 1) (L ^ (k + 1)) * ((d : ℚ) + 1) =
        ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff d (L ^ k * PowerSeries.derivative ℚ L) := by
      have hc := PowerSeries.coeff_derivative (L ^ (k + 1)) d
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, mul_assoc,
        show ((k + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((k + 1 : ℕ) : ℚ) by simp,
        PowerSeries.coeff_C_mul] at hc
      exact hc.symm
    have hfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [mul_assoc, h1, hfac]
    field_simp
  rw [Finset.sum_congr rfl hterm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  calc
    (∑ i ∈ Finset.range (d + 1),
        PowerSeries.coeff i (formalExpQ L) * PowerSeries.coeff (d - i) (PowerSeries.derivative ℚ L))
        = ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
            1 / (k.factorial : ℚ) *
              (PowerSeries.coeff i (L ^ k) *
                PowerSeries.coeff (d - i) (PowerSeries.derivative ℚ L)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [formalExpQ, PowerSeries.coeff_mk, Finset.sum_mul]
          have hext : (∑ k ∈ Finset.range (i + 1),
              1 / (k.factorial : ℚ) * PowerSeries.coeff i (L ^ k) *
                PowerSeries.coeff (d - i) (PowerSeries.derivative ℚ L)) =
              ∑ k ∈ Finset.range (d + 1),
                1 / (k.factorial : ℚ) * PowerSeries.coeff i (L ^ k) *
                  PowerSeries.coeff (d - i) (PowerSeries.derivative ℚ L) := by
            refine Finset.sum_subset (Finset.range_mono (by simp at hi; omega)) fun k _ hk => ?_
            simp only [Finset.mem_range, not_lt] at hk
            rw [coeff_pow_eq_zero_of_constantCoeff_zero hL hk, mul_zero, zero_mul]
          rw [hext]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma formalExpQ_neg_mul (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) :
    formalExpQ (-L) * formalExpQ L = 1 := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_formalExpQ L hL,
      derivative_formalExpQ (-L) (by simp [hL]), map_neg, PowerSeries.derivative_one]
    ring
  · simp [formalExpQ_constantCoeff]

private lemma formalExpQ_formalLogSeriesQ (B : PowerSeries ℚ)
    (hB : PowerSeries.constantCoeff B = 1) :
    formalExpQ (formalLogSeriesQ B) = B := by
  let L := formalLogSeriesQ B
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [L, formalLogSeriesQ]
  have h1 : formalExpQ (-L) * B = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        derivative_formalExpQ (-L) (by simp [hL0]), map_neg,
        derivative_formalLogSeriesQ B hB, PowerSeries.derivative_one]
      have hmul : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B (by simp [hB])
      calc
        formalExpQ (-L) * PowerSeries.derivative ℚ B +
            B * (formalExpQ (-L) * -(PowerSeries.derivative ℚ B * B⁻¹))
            = formalExpQ (-L) * PowerSeries.derivative ℚ B * (1 - B * B⁻¹) := by ring
        _ = 0 := by rw [hmul, sub_self, mul_zero]
    · simp [hB, formalExpQ_constantCoeff]
  calc
    formalExpQ L = formalExpQ L * (formalExpQ (-L) * B) := by rw [h1, mul_one]
    _ = (formalExpQ (-L) * formalExpQ L) * B := by ring
    _ = B := by rw [formalExpQ_neg_mul L hL0, one_mul]

private lemma formalLogSeriesQ_formalExpQ (L : PowerSeries ℚ)
    (hL : PowerSeries.constantCoeff L = 0) :
    formalLogSeriesQ (formalExpQ L) = L := by
  have hE0 : PowerSeries.constantCoeff (formalExpQ L) = 1 := formalExpQ_constantCoeff L
  apply PowerSeries.derivative.ext
  · rw [derivative_formalLogSeriesQ (formalExpQ L) hE0, derivative_formalExpQ L hL]
    have hmul : formalExpQ L * (formalExpQ L)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [hE0])
    calc
      formalExpQ L * PowerSeries.derivative ℚ L * (formalExpQ L)⁻¹
          = (formalExpQ L * (formalExpQ L)⁻¹) * PowerSeries.derivative ℚ L := by ring
      _ = PowerSeries.derivative ℚ L := by rw [hmul, one_mul]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [formalLogSeriesQ, hL]

/-- Full resolution of Conjectures (1) and (2) of Paul D. Hanna (OEIS A363574, June 10, 2023):
there exists a unique integral formal power series `A ∈ ℤ[[x]]` satisfying
`θ_4(x) = ∑_{n ∈ ℤ} x^n * (2 * A(x) - x^n)^(n - 1)` formally in `LaurentSeries ℚ`, and for every
`n ≥ 1` the coefficient `[x^n / n] log(A(x)) = n * [x^n] log(A(x))` is an integer `m` satisfying
`m ≡ 0 (mod 2)` and (`m ≡ 2 (mod 4)` iff `n` is a square or twice a square). -/
theorem hanna_a363574_conjectures :
    (∃! A : PowerSeries ℤ, SatisfiesTheta4Eq A) ∧
      ∀ A : PowerSeries ℤ, SatisfiesTheta4Eq A → ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℤ, (m : ℚ) = (n : ℚ) * formalLogCoeff A n ∧
          m ≡ 0 [ZMOD 2] ∧ (m ≡ 2 [ZMOD 4] ↔ IsSquareOrTwiceSquare n) := by
  refine ⟨?_, ?_⟩
  · simp_rw [satisfiesTheta4Eq_iff]
    exact (existsUnique_bilateral_solution_iff theta4Series).2
      theta4_even_coeffs.1 theta4_even_coeffs.2
  · intro A hA n hn
    have hA0 : PowerSeries.constantCoeff A = 1 :=
      constantCoeff_eq_one_of_satisfies theta4_even_coeffs.1 ((satisfiesTheta4Eq_iff A).mp hA)
    obtain ⟨h2, h4⟩ := logDerivCoeff_mod_two_and_four A hA n hn
    exact ⟨logDerivCoeff A n, formalLogCoeff_eq_logDerivCoeff A hA0 n hn, h2, h4⟩

/-- Full resolution of Conjectures (1) and (2) of Paul D. Hanna for the paired logarithmic series
OEIS A363568 (June 11, 2023): there exists a unique `L ∈ ℚ[[x]]` with `L(0) = 0` satisfying
`θ_4(x) = ∑_{n ∈ ℤ} x^n * (2 * exp(L(x)) - x^n)^(n - 1)` formally in `LaurentSeries ℚ`, and for
every `n ≥ 1` the term `a_{363568}(n) = n * [x^n] L(x)` is an integer `m` with `m ≡ 0 (mod 2)` and
(`m ≡ 2 (mod 4)` iff `n` is a square or twice a square). -/
theorem hanna_a363568_conjectures :
    (∃! L : PowerSeries ℚ, SatisfiesA363568Eq L) ∧
      ∀ L : PowerSeries ℚ, SatisfiesA363568Eq L → ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℤ, (m : ℚ) = (n : ℚ) * PowerSeries.coeff n L ∧
          m ≡ 0 [ZMOD 2] ∧ (m ≡ 2 [ZMOD 4] ↔ IsSquareOrTwiceSquare n) := by
  -- Show uniqueness of B ∈ 1 + x ℚ[[x]] solving θ_4 = ∑ x^n (2 B - x^n)^(n-1).
  obtain ⟨A, hA, hAuniq⟩ := hanna_a363574_conjectures.1
  have hA1 : SatisfiesBilateralEq theta4Series A := (satisfiesTheta4Eq_iff A).mp hA
  have hA0 : PowerSeries.constantCoeff A = 1 :=
    constantCoeff_eq_one_of_satisfies theta4_even_coeffs.1 hA1
  let AQ : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) A
  have hAQ0 : PowerSeries.constantCoeff AQ = 1 := by simp [AQ, constantCoeff_map_int, hA0]
  have hBuniq : ∀ B : PowerSeries ℚ, PowerSeries.constantCoeff B = 1 →
      HasFormalBilateralSum
        (fun n : ℤ => laurentX ^ n * (2 * (B : LaurentSeries ℚ) - laurentX ^ n) ^ (n - 1))
        (toLaurentQ theta4Series) →
      B = AQ := by
    intro B hB0 hBsum
    let tQ : PowerSeries ℚ → ℤ → PowerSeries ℚ := fun P n =>
      match n with
      | Int.ofNat 0 => (2 * P - 1)⁻¹
      | Int.ofNat (k + 1) => PowerSeries.X ^ (k + 1) * (2 * P - PowerSeries.X ^ (k + 1)) ^ k
      | Int.negSucc k =>
          (-1 : PowerSeries ℚ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
            ((1 - PowerSeries.X ^ (k + 1) * (2 * P))⁻¹) ^ (k + 2)
    have hcoeff_eq : ∀ P : PowerSeries ℚ, PowerSeries.constantCoeff P = 1 →
        HasFormalBilateralSum
          (fun n : ℤ => laurentX ^ n * (2 * (P : LaurentSeries ℚ) - laurentX ^ n) ^ (n - 1))
          (toLaurentQ theta4Series) →
        ∀ d : ℕ, (∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), PowerSeries.coeff d (tQ P n)) =
          ((PowerSeries.coeff (R := ℤ) d theta4Series : ℤ) : ℚ) := by
      intro P hP0 hPs d
      have h2P : PowerSeries.constantCoeff (2 * P) ≠ 1 := by
        rw [map_mul, map_ofNat, hP0]; norm_num
      have hsum := hasFormalBilateralSum_sum_eq hPs (d : ℤ) (Finset.Icc (-(d : ℤ)) (d : ℤ)) ?_
      · simp only [toLaurentQ, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
          Int.coe_castRingHom] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hbn := bilateral_summand_general_ps (2 * P) h2P n
        rw [map_mul, map_ofNat (HahnSeries.ofPowerSeries ℤ ℚ) 2] at hbn
        rw [hbn, LaurentSeries.coeff_coe_powerSeries]
      · intro n hn
        have hbn := bilateral_summand_general_ps (2 * P) h2P n
        rw [map_mul, map_ofNat (HahnSeries.ofPowerSeries ℤ ℚ) 2] at hbn
        rw [hbn, LaurentSeries.coeff_coe_powerSeries]
        rw [Finset.mem_Icc, not_and_or] at hn
        cases n with
        | ofNat m =>
            cases m with
            | zero => simp at hn
            | succ k =>
                simp only [Int.ofNat_eq_natCast] at hn
                exact coeff_X_pow_mul_eq_zero _ (by omega)
        | negSucc k =>
            have hsq : d < (k + 1) ^ 2 := by
              have hlt : d < k + 1 := by omega
              nlinarith
            dsimp only
            rw [show (-1 : PowerSeries ℚ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
                  ((1 - PowerSeries.X ^ (k + 1) * (2 * P))⁻¹) ^ (k + 2) =
                PowerSeries.X ^ ((k + 1) ^ 2) * ((-1 : PowerSeries ℚ) ^ (k + 2) *
                  ((1 - PowerSeries.X ^ (k + 1) * (2 * P))⁻¹) ^ (k + 2)) by ring]
            exact coeff_X_pow_mul_eq_zero _ hsq
    have hpowQ : ∀ {P Q : PowerSeries ℚ} {d : ℕ},
        (∀ i < d, PowerSeries.coeff i P = PowerSeries.coeff i Q) →
        ∀ k i, i < d → PowerSeries.coeff i (P ^ k) = PowerSeries.coeff i (Q ^ k) := by
      intro P Q d h k
      induction k with
      | zero => intro _ _; rfl
      | succ r ih =>
          intro i hi
          rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [ih p.1 (by omega), h p.2 (by omega)]
    have hinvQ : ∀ {P Q : PowerSeries ℚ} {d : ℕ},
        (∀ i ≤ d, PowerSeries.coeff i P = PowerSeries.coeff i Q) →
        ∀ i ≤ d, PowerSeries.coeff i P⁻¹ = PowerSeries.coeff i Q⁻¹ := by
      intro P Q d h i hi
      induction i using Nat.strong_induction_on with
      | h j ih =>
          rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv]
          have h0 : PowerSeries.constantCoeff P = PowerSeries.constantCoeff Q := by
            simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h 0 (by omega)
          rw [h0]
          by_cases hj0 : j = 0
          · simp [hj0]
          · rw [if_neg hj0, if_neg hj0]
            congr 1
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpa := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            split_ifs with hlt
            · rw [ih p.2 hlt (by omega), h p.1 (by omega)]
            · rfl
    have hB_eq := hcoeff_eq B hB0 hBsum
    have hA_eq := hcoeff_eq AQ hAQ0 hA1
    ext d
    induction d using Nat.strong_induction_on with
    | h m ih =>
        cases m with
        | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hB0.trans hAQ0.symm
        | succ r =>
            have heq := (hB_eq (r + 1)).trans (hA_eq (r + 1)).symm
            have h0in : (0 : ℤ) ∈ Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) := by
              rw [Finset.mem_Icc]; omega
            rw [← Finset.add_sum_erase _ _ h0in, ← Finset.add_sum_erase _ _ h0in] at heq
            have hrest : ∀ n ∈ (Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ)).erase 0,
                PowerSeries.coeff (r + 1) (tQ B n) = PowerSeries.coeff (r + 1) (tQ AQ n) := by
              intro n hn
              have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
              cases n with
              | ofNat u =>
                  cases u with
                  | zero => exact absurd rfl hn0
                  | succ k =>
                      simp only [tQ, PowerSeries.coeff_X_pow_mul']
                      split_ifs with hle
                      · refine hpowQ (d := r + 1)
                          (fun i hi => by simp [map_sub, coeff_two_mul_rat, ih i hi]) k _
                          (by omega)
                      · rfl
              | negSucc k =>
                  simp only [tQ]
                  have hrew : ∀ P : PowerSeries ℚ,
                      PowerSeries.coeff (r + 1)
                        ((-1 : PowerSeries ℚ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
                          ((1 - PowerSeries.X ^ (k + 1) * (2 * P))⁻¹) ^ (k + 2)) =
                      (-1 : ℚ) ^ (k + 2) * PowerSeries.coeff (r + 1)
                        (PowerSeries.X ^ ((k + 1) ^ 2) *
                          ((1 - PowerSeries.X ^ (k + 1) * (2 * P))⁻¹) ^ (k + 2)) := by
                    intro P
                    rw [show (-1 : PowerSeries ℚ) ^ (k + 2) * PowerSeries.X ^ ((k + 1) ^ 2) *
                          ((1 - PowerSeries.X ^ (k + 1) * (2 * P))⁻¹) ^ (k + 2) =
                        ((-1 : ℚ) ^ (k + 2)) • (PowerSeries.X ^ ((k + 1) ^ 2) *
                          ((1 - PowerSeries.X ^ (k + 1) * (2 * P))⁻¹) ^ (k + 2)) by
                        rw [Algebra.smul_def, map_pow, map_neg, map_one]; ring,
                      PowerSeries.coeff_smul, smul_eq_mul]
                  rw [hrew B, hrew AQ, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
                  split_ifs with hle
                  · congr 1
                    have hlt : r + 1 - (k + 1) ^ 2 < r + 1 := by
                      have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
                      omega
                    refine hpowQ (d := r + 1) (fun i hi => ?_) (k + 2) _ hlt
                    refine hinvQ (d := r + 1) (fun j hj => ?_) i (by omega)
                    simp only [map_sub, PowerSeries.coeff_X_pow_mul', coeff_two_mul_rat]
                    split_ifs with hkj
                    · rw [ih (j - (k + 1)) (by omega)]
                    · rfl
                  · rfl
            rw [Finset.sum_congr rfl hrest] at heq
            have hn0 : PowerSeries.coeff (r + 1) (tQ B 0) =
                PowerSeries.coeff (r + 1) (tQ AQ 0) := by linarith
            dsimp only [tQ] at hn0
            rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv,
              if_neg (Nat.succ_ne_zero r), if_neg (Nat.succ_ne_zero r)] at hn0
            have hc1B : PowerSeries.constantCoeff (2 * B - 1) = 1 := by
              rw [map_sub, map_mul, map_ofNat, map_one, hB0]; norm_num
            have hc1A : PowerSeries.constantCoeff (2 * AQ - 1) = 1 := by
              rw [map_sub, map_mul, map_ofNat, map_one, hAQ0]; norm_num
            simp only [hc1B, hc1A, inv_one, neg_one_mul, neg_inj, ← Finset.sum_filter] at hn0
            have h0m : ((r + 1, 0) : ℕ × ℕ) ∈
                (Finset.HasAntidiagonal.antidiagonal (r + 1)).filter (fun x => x.2 < r + 1) := by
              simp
            rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h0m] at hn0
            have her : ∀ p ∈
                ((Finset.HasAntidiagonal.antidiagonal (r + 1)).filter (fun x => x.2 < r + 1)).erase
                  (r + 1, 0),
                PowerSeries.coeff p.1 (2 * B - 1) * PowerSeries.coeff p.2 (2 * B - 1)⁻¹ =
                  PowerSeries.coeff p.1 (2 * AQ - 1) * PowerSeries.coeff p.2 (2 * AQ - 1)⁻¹ := by
              intro p hp
              simp only [Finset.mem_erase, Finset.mem_filter,
                Finset.HasAntidiagonal.mem_antidiagonal] at hp
              have hp1 : p.1 < r + 1 := by
                rcases p with ⟨p1, p2⟩
                by_cases hp2 : p2 = 0
                · exfalso; apply hp.1; ext <;> simp_all
                · omega
              have hsubQ : ∀ (S : PowerSeries ℚ) (i : ℕ),
                  PowerSeries.coeff i (2 * S - 1) =
                    2 * PowerSeries.coeff i S - PowerSeries.coeff i 1 := by
                intro S i
                rw [map_sub (PowerSeries.coeff i), coeff_two_mul_rat]
              rw [hinvQ (P := 2 * B - 1) (Q := 2 * AQ - 1) (d := r)
                (fun j hj => by rw [hsubQ B j, hsubQ AQ j, ih j (by omega)]) p.2 (by omega),
                hsubQ B p.1, hsubQ AQ p.1, ih p.1 hp1]
            rw [Finset.sum_congr rfl her] at hn0
            have h0iB : PowerSeries.coeff 0 (2 * B - 1)⁻¹ = 1 := by
              simp [PowerSeries.coeff_zero_eq_constantCoeff, hc1B]
            have h0iA : PowerSeries.coeff 0 (2 * AQ - 1)⁻¹ = 1 := by
              simp [PowerSeries.coeff_zero_eq_constantCoeff, hc1A]
            have htop : ∀ P : PowerSeries ℚ,
                PowerSeries.coeff (r + 1) (2 * P - 1) = 2 * PowerSeries.coeff (r + 1) P := by
              intro P; simp [map_sub, PowerSeries.coeff_one, coeff_two_mul_rat]
            rw [h0iB, h0iA, mul_one, mul_one, htop B, htop AQ] at hn0
            linarith
  let L0 : PowerSeries ℚ := formalLogSeriesQ AQ
  have hL0c : PowerSeries.constantCoeff L0 = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [L0, formalLogSeriesQ]
  have hL0sol : SatisfiesA363568Eq L0 := by
    refine ⟨hL0c, toLaurentQ theta4Series, theta4_hasFormalBilateralSum, ?_⟩
    rw [formalExpQ_formalLogSeriesQ AQ hAQ0]
    exact hA1
  have hLuniq : ∀ L : PowerSeries ℚ, SatisfiesA363568Eq L → L = L0 := by
    rintro L ⟨hLc, S, hS, hLs⟩
    rw [hasFormalBilateralSum_unique hS theta4_hasFormalBilateralSum] at hLs
    have hexp := hBuniq (formalExpQ L) (formalExpQ_constantCoeff L) hLs
    rw [← formalLogSeriesQ_formalExpQ L hLc, hexp]
  refine ⟨⟨L0, hL0sol, hLuniq⟩, ?_⟩
  intro L hL n hn
  rw [hLuniq L hL]
  have hc : PowerSeries.coeff n L0 = formalLogCoeff A n := by
    simp [L0, formalLogSeriesQ, formalLogCoeff, AQ, show n ≠ 0 by omega]
  rw [hc]
  exact hanna_a363574_conjectures.2 A hA n hn

private lemma initial_coeffs_a363574 (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    PowerSeries.coeff 0 A = 1 ∧ PowerSeries.coeff 1 A = 2 ∧
      PowerSeries.coeff 2 A = 11 ∧ PowerSeries.coeff 3 A = 70 := by
  obtain ⟨hA0, hsol⟩ := (satisfiesBilateralEq_iff_eq theta4_even_coeffs.1).mp
    ((satisfiesTheta4Eq_iff A).mp hA)
  have ha0 : PowerSeries.coeff 0 A = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hA0
  have hB0 : PowerSeries.coeff 0 (2 * A - 1) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_ofNat, map_one, hA0]
    norm_num
  have hBk : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k (2 * A - 1) = 2 * PowerSeries.coeff k A := by
    intro k hk
    rw [map_sub, coeff_two_mul_int, PowerSeries.coeff_one, if_neg (by omega), sub_zero]
  have hBU : (2 * A - 1) * PowerSeries.invOfUnit (2 * A - 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit (2 * A - 1) 1 (by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff])
  have hU0 : PowerSeries.coeff 0 (PowerSeries.invOfUnit (2 * A - 1) 1) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    rfl
  have hbu_k : ∀ k : ℕ, 1 ≤ k →
      (∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i (2 * A - 1) *
          PowerSeries.coeff (k - i) (PowerSeries.invOfUnit (2 * A - 1) 1)) = 0 := by
    intro k hk
    have hc := congr_arg (PowerSeries.coeff k) hBU
    rwa [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one, if_neg (by omega)] at hc
  let Q1 : PowerSeries ℤ := 1 - 2 * PowerSeries.X ^ (0 + 1) * A
  have hQ0 : PowerSeries.coeff 0 Q1 = 1 := by
    simp only [Q1, zero_add, pow_one, mul_assoc, map_sub, PowerSeries.coeff_one, ↓reduceIte,
      coeff_two_mul_int, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
  have hQV : Q1 * PowerSeries.invOfUnit Q1 1 = 1 :=
    PowerSeries.mul_invOfUnit Q1 1 (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff])
  have hV0 : PowerSeries.coeff 0 (PowerSeries.invOfUnit Q1 1) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    rfl
  have hQk : ∀ k : ℕ, PowerSeries.coeff (k + 1) Q1 = -2 * PowerSeries.coeff k A := by
    intro k
    simp only [Q1, zero_add, pow_one, mul_assoc, map_sub, PowerSeries.coeff_one,
      Nat.add_one_ne_zero, ↓reduceIte, coeff_two_mul_int, PowerSeries.coeff_succ_X_mul, zero_sub,
      neg_mul]
  have hV1 : PowerSeries.coeff 1 (PowerSeries.invOfUnit Q1 1) = 2 := by
    have hc := congr_arg (PowerSeries.coeff 1) hQV
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hQ0, hQk 0, ha0, hV0,
      PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at hc
    linarith
  have hneg1_simp : ∀ W : PowerSeries ℤ,
      (-1 : PowerSeries ℤ) ^ (0 + 2) * PowerSeries.X ^ ((0 + 1) ^ 2) * W ^ (0 + 2) =
        PowerSeries.X * W ^ 2 := by
    intro W; simp only [zero_add, even_two, Even.neg_one_pow, one_pow, pow_one, one_mul]
  have htm1_eq : intBilateralTerm A (-1) = PowerSeries.X * (PowerSeries.invOfUnit Q1 1) ^ 2 := by
    rw [show (-1 : ℤ) = Int.negSucc 0 from rfl, intBilateralTerm]
    exact hneg1_simp (PowerSeries.invOfUnit Q1 1)
  have ht0_eq : intBilateralTerm A 0 = PowerSeries.invOfUnit (2 * A - 1) 1 := by
    rw [show (0 : ℤ) = Int.ofNat 0 from rfl, intBilateralTerm]
  have htp1_eq : intBilateralTerm A 1 = PowerSeries.X := by
    rw [show (1 : ℤ) = Int.ofNat (Nat.succ 0) from rfl, intBilateralTerm, zero_add, pow_one,
      pow_zero, mul_one]
  have htp2_eq : intBilateralTerm A 2 = PowerSeries.X ^ 2 * (2 * A - PowerSeries.X ^ 2) := by
    rw [show (2 : ℤ) = Int.ofNat (Nat.succ 1) from rfl, intBilateralTerm, pow_one]
  have htp3_eq : intBilateralTerm A 3 = PowerSeries.X ^ 3 * (2 * A - PowerSeries.X ^ 3) ^ 2 := by
    rw [show (3 : ℤ) = Int.ofNat (Nat.succ 2) from rfl, intBilateralTerm]
  have htm2_zero : ∀ d : ℕ, d < 4 → PowerSeries.coeff d (intBilateralTerm A (-2)) = 0 := by
    intro d hd
    rw [show (-2 : ℤ) = Int.negSucc 1 from rfl, intBilateralTerm,
      show (-1 : PowerSeries ℤ) ^ (1 + 2) = -1 by norm_num, neg_one_mul, neg_mul, map_neg,
      coeff_X_pow_mul_eq_zero _ (show d < (1 + 1) ^ 2 by omega), neg_zero]
  have htm3_zero : PowerSeries.coeff 3 (intBilateralTerm A (-3)) = 0 := by
    rw [show (-3 : ℤ) = Int.negSucc 2 from rfl, intBilateralTerm,
      show (-1 : PowerSeries ℤ) ^ (2 + 2) = 1 by norm_num, one_mul]
    exact coeff_X_pow_mul_eq_zero _ (show 3 < (2 + 1) ^ 2 by omega)
  have hsec : ∀ d : ℕ,
      (∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), PowerSeries.coeff d (intBilateralTerm A n)) =
        PowerSeries.coeff d theta4Series := by
    intro d
    have hc := congr_arg (PowerSeries.coeff d) hsol
    rwa [intBilateralSeries, PowerSeries.coeff_mk] at hc
  have ha1 : PowerSeries.coeff 1 A = 2 := by
    have h1 := hsec 1
    have hset : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset] at h1
    repeat rw [Finset.sum_insert (by norm_num)] at h1
    rw [Finset.sum_singleton, htm1_eq, ht0_eq, htp1_eq] at h1
    have htm1 : PowerSeries.coeff 1 (PowerSeries.X * (PowerSeries.invOfUnit Q1 1) ^ 2) = 1 := by
      rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hV0, mul_one]
    have hth1 : PowerSeries.coeff 1 theta4Series = -2 := by
      rw [theta4Series, PowerSeries.coeff_mk, if_neg (by omega), Finset.Icc_self,
        Finset.sum_singleton]; norm_num
    rw [htm1, PowerSeries.coeff_X, if_pos rfl, hth1] at h1
    have hu1 := hbu_k 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hB0, hBk 1 (by omega),
      hU0] at hu1
    linarith
  have hU1 : PowerSeries.coeff 1 (PowerSeries.invOfUnit (2 * A - 1) 1) = -4 := by
    have hu1 := hbu_k 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hB0, hBk 1 (by omega),
      hU0, ha1] at hu1
    linarith
  have hV2 : PowerSeries.coeff 2 (PowerSeries.invOfUnit Q1 1) = 8 := by
    have hc := congr_arg (PowerSeries.coeff 2) hQV
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hQ0, hQk 0, hQk 1, ha0,
      ha1, hV0, hV1, PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at hc
    linarith
  have ha2 : PowerSeries.coeff 2 A = 11 := by
    have h2 := hsec 2
    have hset : Finset.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ) = {-2, -1, 0, 1, 2} := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset] at h2
    repeat rw [Finset.sum_insert (by norm_num)] at h2
    rw [Finset.sum_singleton, htm2_zero 2 (by omega), htm1_eq, ht0_eq, htp1_eq, htp2_eq] at h2
    have htm1 : PowerSeries.coeff 2 (PowerSeries.X * (PowerSeries.invOfUnit Q1 1) ^ 2) = 4 := by
      rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hV0, hV1]
      norm_num
    have htp2 : PowerSeries.coeff 2 (PowerSeries.X ^ 2 * (2 * A - PowerSeries.X ^ 2)) = 2 := by
      rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, map_sub, coeff_two_mul_int,
        ha0, PowerSeries.coeff_X_pow, if_neg (by omega)]
      norm_num
    have hth2 : PowerSeries.coeff 2 theta4Series = 0 := by
      rw [theta4Series, PowerSeries.coeff_mk, if_neg (by omega)]
      have hi : Finset.Icc 1 2 = {1, 2} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hi]; norm_num
    rw [htm1, PowerSeries.coeff_X, if_neg (by omega), htp2, hth2] at h2
    have hu2 := hbu_k 2 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hB0, hBk 1 (by omega),
      hBk 2 (by omega), hU0, hU1, ha1] at hu2
    linarith
  have hU2 : PowerSeries.coeff 2 (PowerSeries.invOfUnit (2 * A - 1) 1) = -6 := by
    have hu2 := hbu_k 2 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hB0, hBk 1 (by omega),
      hBk 2 (by omega), hU0, hU1, ha1, ha2] at hu2
    linarith
  have ha3 : PowerSeries.coeff 3 A = 70 := by
    have h3 := hsec 3
    have hset : Finset.Icc (-((3 : ℕ) : ℤ)) ((3 : ℕ) : ℤ) = {-3, -2, -1, 0, 1, 2, 3} := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset] at h3
    repeat rw [Finset.sum_insert (by norm_num)] at h3
    rw [Finset.sum_singleton, htm3_zero, htm2_zero 3 (by omega), htm1_eq, ht0_eq, htp1_eq,
      htp2_eq, htp3_eq] at h3
    have htm1 : PowerSeries.coeff 3 (PowerSeries.X * (PowerSeries.invOfUnit Q1 1) ^ 2) = 20 := by
      rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hV0, hV1, hV2]
      norm_num
    have htp2 : PowerSeries.coeff 3 (PowerSeries.X ^ 2 * (2 * A - PowerSeries.X ^ 2)) = 4 := by
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), show 3 - 2 = 1 from rfl, map_sub,
        coeff_two_mul_int, ha1, PowerSeries.coeff_X_pow, if_neg (by omega)]
      norm_num
    have htp3 : PowerSeries.coeff 3 (PowerSeries.X ^ 3 * (2 * A - PowerSeries.X ^ 3) ^ 2) = 4 := by
      rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_sub, map_mul, map_ofNat, hA0,
        map_pow, PowerSeries.constantCoeff_X]
      norm_num
    have hth3 : PowerSeries.coeff 3 theta4Series = 0 := by
      rw [theta4Series, PowerSeries.coeff_mk, if_neg (by omega)]
      have hi : Finset.Icc 1 3 = {1, 2, 3} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hi]; norm_num
    rw [htm1, PowerSeries.coeff_X, if_neg (by omega), htp2, htp3, hth3] at h3
    have hu3 := hbu_k 3 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hB0, hBk 1 (by omega),
      hBk 2 (by omega), hBk 3 (by omega), hU0, hU1, hU2, ha1, ha2] at hu3
    linarith
  exact ⟨ha0, ha1, ha2, ha3⟩

/-- Verification of the initial coefficients of OEIS A363574 (`a(0..3) = 1, 2, 11, 70`) and
OEIS A363568 (`L(1..3) = 2, 18, 152`), matching the published sequence data. -/
theorem initial_terms_a363574_and_a363568 (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    PowerSeries.coeff 0 A = 1 ∧ PowerSeries.coeff 1 A = 2 ∧
      PowerSeries.coeff 2 A = 11 ∧ PowerSeries.coeff 3 A = 70 ∧
      logDerivCoeff A 1 = 2 ∧ logDerivCoeff A 2 = 18 ∧ logDerivCoeff A 3 = 152 := by
  obtain ⟨ha0, ha1, ha2, ha3⟩ := initial_coeffs_a363574 A hA
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  -- Compute logDerivCoeff A 1, 2, 3 from A * invOfUnit A 1 = 1.
  let W := PowerSeries.invOfUnit A 1
  have hAW : A * W = 1 := PowerSeries.mul_invOfUnit A 1 (by simpa using hA0)
  have hW0 : PowerSeries.coeff 0 W = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    rfl
  have hW1 : PowerSeries.coeff 1 W = -2 := by
    have hc := congr_arg (PowerSeries.coeff 1) hAW
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha0, ha1, hW0,
      PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at hc
    linarith
  have hW2 : PowerSeries.coeff 2 W = -7 := by
    have hc := congr_arg (PowerSeries.coeff 2) hAW
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ha0, ha1, ha2, hW0, hW1,
      PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at hc
    linarith
  have hxd : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℤ A) =
      (k : ℤ) * PowerSeries.coeff k A := by
    intro k
    cases k with
    | zero => simp
    | succ j =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast; ring
  have hL1 : logDerivCoeff A 1 = 2 := by
    change PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.derivative ℤ A * W) = 2
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hxd, ha1, hW0]
  have hL2 : logDerivCoeff A 2 = 18 := by
    change PowerSeries.coeff 2 (PowerSeries.X * PowerSeries.derivative ℤ A * W) = 18
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hxd, ha1, ha2, hW0, hW1]
  have hL3 : logDerivCoeff A 3 = 152 := by
    change PowerSeries.coeff 3 (PowerSeries.X * PowerSeries.derivative ℤ A * W) = 152
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hxd, ha1, ha2, ha3, hW0, hW1, hW2]
  exact ⟨ha0, ha1, ha2, ha3, hL1, hL2, hL3⟩

/-! ## Section 6: 3-colored partition congruences, Euler product exponents, and 4-adic family -/

/-- Exact characterization of `threeColorPart k` as `[q^k] ∏_{j=1}^N (1 - q^j)^(-3)` (OEIS A000716)
and exact modulo-4 formulas for all even- and odd-indexed coefficients `a(2*k)` and `a(2*k + 1)` of
OEIS A363574 (including `a(2*k) ≡ p_3(k) (mod 2)` and `2 ∣ a(2*k + 1)`). -/
theorem coeff_mod_four_three_color_partitions (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    (∀ k N : ℕ, k < N →
      threeColorPart k = PowerSeries.coeff k
        (PowerSeries.invOfUnit
          (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 3) 1)) ∧
    (∀ k : ℕ, PowerSeries.coeff (2 * k) A ≡
      threeColorPart k +
        2 * (∑ s ∈ (Finset.Icc 1 k).filter (fun s => 2 * s ^ 2 ≤ k),
          threeColorPart (k - 2 * s ^ 2)) +
        2 * (∑ m ∈ (Finset.Icc 1 k).filter (fun m => m * (m + 1) ≤ k),
          threeColorPart (k - m * (m + 1))) [ZMOD 4]) ∧
    (∀ k : ℕ, PowerSeries.coeff (2 * k) A ≡ threeColorPart k [ZMOD 2]) ∧
    (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) A ≡
      2 * (∑ r ∈ (Finset.range (k + 1)).filter (fun r => 2 * r * (r + 1) ≤ k),
        threeColorPart (k - 2 * r * (r + 1))) [ZMOD 4]) ∧
    (∀ k : ℕ, 2 ∣ PowerSeries.coeff (2 * k + 1) A) := by
  have hp3_prod : ∀ k N : ℕ, k < N →
      threeColorPart k = PowerSeries.coeff k
        (PowerSeries.invOfUnit
          (∏ j ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) ^ 3) 1) := by
    intro k N hkN
    exact (coeff_invOfUnit_congr
      (fun i hi => jacobi_cube_product_identity N i (by omega)) k le_rfl).symm
  have hJ0 : PowerSeries.constantCoeff jacobiCube = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [jacobiCube]
  have hinv_stretch : stretchSeries 2 jacobiCube *
      stretchSeries 2 (PowerSeries.invOfUnit jacobiCube 1) = 1 := by
    rw [← stretchSeries_mul_hom 2 (by omega),
      PowerSeries.mul_invOfUnit jacobiCube 1 (by simpa using hJ0)]
    ext d
    simp only [stretchSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · by_cases h2 : 2 ∣ d
      · have : d / 2 ≠ 0 := by obtain ⟨r, rfl⟩ := h2; omega
        simp [h2, hd0, this]
      · simp [h2, hd0]
  have hmc := (master_congruences_mod_two_and_four A hA).2
  have hA_mod4 : SeriesModEq 4 A
      (modFourRemainder * stretchSeries 2 (PowerSeries.invOfUnit jacobiCube 1)) := by
    have hm := seriesModEq_mul hmc
      (seriesModEq_refl 4 (stretchSeries 2 (PowerSeries.invOfUnit jacobiCube 1)))
    rwa [mul_assoc, hinv_stretch, mul_one] at hm
  let W2 : PowerSeries ℤ := stretchSeries 2 (PowerSeries.invOfUnit jacobiCube 1)
  have hW2 : ∀ d : ℕ, PowerSeries.coeff d W2 = if 2 ∣ d then threeColorPart (d / 2) else 0 :=
    fun d => by simp [W2, stretchSeries, threeColorPart]
  have hmul_sum : ∀ (S : PowerSeries ℤ) (d : ℕ),
      PowerSeries.coeff d (S * W2) =
        ∑ i ∈ (Finset.range (d + 1)).filter (fun i => 2 ∣ d - i),
          PowerSeries.coeff i S * threeColorPart ((d - i) / 2) := by
    intro S d
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW2 (d - i)]
    by_cases h : 2 ∣ d - i <;> simp [h]
  let Q1 : PowerSeries ℤ :=
    PowerSeries.mk fun d => ∑ j ∈ Finset.Icc 1 d, if j ^ 2 = d then (1 : ℤ) else 0
  let P4 : PowerSeries ℤ :=
    PowerSeries.mk fun d => ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0
  have heven : ∀ k : ℕ, PowerSeries.coeff (2 * k) A ≡
      threeColorPart k +
        2 * (∑ s ∈ (Finset.Icc 1 k).filter (fun s => 2 * s ^ 2 ≤ k),
          threeColorPart (k - 2 * s ^ 2)) +
        2 * (∑ m ∈ (Finset.Icc 1 k).filter (fun m => m * (m + 1) ≤ k),
          threeColorPart (k - m * (m + 1))) [ZMOD 4] := by
    intro k
    refine (hA_mod4 (2 * k)).trans (modEq_of_eq ?_)
    change PowerSeries.coeff (2 * k) ((1 + 2 * Q1 + 2 * P4) * W2) = _
    simp only [add_mul, one_mul, map_add, mul_assoc,
      show (2 : PowerSeries ℤ) * (Q1 * W2) = PowerSeries.C 2 * (Q1 * W2) from rfl,
      show (2 : PowerSeries ℤ) * (P4 * W2) = PowerSeries.C 2 * (P4 * W2) from rfl,
      PowerSeries.coeff_C_mul]
    congr 1
    · congr 1
      · simp [hW2, Nat.mul_div_cancel_left k (by omega : 0 < 2)]
      · congr 1
        rw [hmul_sum Q1 (2 * k)]
        simp only [Q1, PowerSeries.coeff_mk, Finset.sum_mul, Finset.sum_sigma']
        let S1 := ((Finset.range (2 * k + 1)).filter (fun i => 2 ∣ 2 * k - i)).sigma
          fun i => (Finset.Icc 1 i).filter (fun j => j ^ 2 = i)
        have hflt : (∑ p ∈ ((Finset.range (2 * k + 1)).filter (fun i => 2 ∣ 2 * k - i)).sigma
            (fun i => Finset.Icc 1 i),
            (if p.2 ^ 2 = p.1 then (1 : ℤ) else 0) * threeColorPart ((2 * k - p.1) / 2)) =
            ∑ p ∈ S1, threeColorPart ((2 * k - p.1) / 2) := by
          rw [← Finset.sum_subset (s₁ := S1)
            (fun p hp => by
              simp only [S1, Finset.mem_sigma, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
            (fun p hp hnp => by
              have hne : p.2 ^ 2 ≠ p.1 := fun heq => hnp (by
                rcases p with ⟨i, j⟩
                simp only [S1, Finset.mem_sigma, Finset.mem_filter] at hp ⊢
                exact ⟨hp.1, hp.2, heq⟩)
              rw [if_neg hne, zero_mul])]
          exact Finset.sum_congr rfl fun p hp => by simp [S1] at hp; simp [hp.2.2]
        rw [hflt]
        refine Finset.sum_bij (fun p _ => p.2 / 2) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          simp only [S1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
            Finset.mem_Icc] at hp ⊢
          have hj2 : 2 ∣ j := by
            have h2i : 2 ∣ i := by omega
            have : Even (j ^ 2) := even_iff_two_dvd.mpr (hp.2.2.symm ▸ h2i)
            exact (Nat.even_pow.mp this).1.two_dvd
          obtain ⟨s, rfl⟩ := hj2
          rw [Nat.mul_div_cancel_left s (by omega)]
          have hi : 4 * s ^ 2 = i := by linarith [hp.2.2]
          exact ⟨⟨by omega, by nlinarith⟩, by omega⟩
        · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
          simp only [S1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
            Finset.mem_Icc] at h₁ h₂
          have hev1 : 2 ∣ j₁ := (Nat.even_pow.mp (even_iff_two_dvd.mpr
            (by rw [h₁.2.2]; omega))).1.two_dvd
          have hev2 : 2 ∣ j₂ := (Nat.even_pow.mp (even_iff_two_dvd.mpr
            (by rw [h₂.2.2]; omega))).1.two_dvd
          dsimp only at heq
          have hj : j₁ = j₂ := by omega
          have hi : i₁ = i₂ := by rw [← h₁.2.2, ← h₂.2.2, hj]
          ext <;> simp [hi, hj]
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_Icc] at hs
          refine ⟨⟨4 * s ^ 2, 2 * s⟩, ?_, Nat.mul_div_cancel_left s (by omega)⟩
          simp only [S1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          exact ⟨⟨by omega, ⟨k - 2 * s ^ 2, by omega⟩⟩, ⟨by omega, by nlinarith⟩, by ring⟩
        · rintro ⟨i, j⟩ hp
          simp only [S1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
            Finset.mem_Icc] at hp
          have hj2 : 2 ∣ j := (Nat.even_pow.mp (even_iff_two_dvd.mpr
            (by rw [hp.2.2]; omega))).1.two_dvd
          obtain ⟨s, rfl⟩ := hj2
          rw [Nat.mul_div_cancel_left s (by omega), ← hp.2.2]
          congr 1
          have : 2 * k - (2 * s) ^ 2 = 2 * (k - 2 * s ^ 2) := by
            have : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
            omega
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
    · congr 1
      rw [hmul_sum P4 (2 * k)]
      simp only [P4, PowerSeries.coeff_mk, Finset.sum_mul, Finset.sum_sigma']
      let S2 := ((Finset.range (2 * k + 1)).filter (fun i => 2 ∣ 2 * k - i)).sigma
        fun i => (Finset.Icc 1 i).filter (fun m => 2 * m * (m + 1) = i)
      have hflt : (∑ p ∈ ((Finset.range (2 * k + 1)).filter (fun i => 2 ∣ 2 * k - i)).sigma
          (fun i => Finset.Icc 1 i),
          (if 2 * p.2 * (p.2 + 1) = p.1 then (1 : ℤ) else 0) *
            threeColorPart ((2 * k - p.1) / 2)) =
          ∑ p ∈ S2, threeColorPart ((2 * k - p.1) / 2) := by
        rw [← Finset.sum_subset (s₁ := S2)
          (fun p hp => by
            simp only [S2, Finset.mem_sigma, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
          (fun p hp hnp => by
            have hne : 2 * p.2 * (p.2 + 1) ≠ p.1 := fun heq => hnp (by
              rcases p with ⟨i, m⟩
              simp only [S2, Finset.mem_sigma, Finset.mem_filter] at hp ⊢
              exact ⟨hp.1, hp.2, heq⟩)
            rw [if_neg hne, zero_mul])]
        exact Finset.sum_congr rfl fun p hp => by simp [S2] at hp; simp [hp.2.2]
      rw [hflt]
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · rintro ⟨i, m⟩ hp
        simp only [S2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.2.1.1, by nlinarith [hp.2.2, hp.1.1]⟩, by nlinarith [hp.2.2, hp.1.1]⟩
      · rintro ⟨i₁, m₁⟩ h₁ ⟨i₂, m₂⟩ h₂ heq
        simp only [S2, Finset.mem_sigma, Finset.mem_filter] at h₁ h₂
        dsimp at heq
        subst heq
        have hi : i₁ = i₂ := h₁.2.2.symm.trans h₂.2.2
        subst hi; rfl
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        refine ⟨⟨2 * m * (m + 1), m⟩, ?_, rfl⟩
        simp only [S2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        have hmk : m * (m + 1) ≤ k := hm.2
        have h2mk : 2 * m * (m + 1) ≤ 2 * k := by linarith
        have hmle : m ≤ 2 * m * (m + 1) := by nlinarith [hm.1.1]
        refine ⟨⟨by omega, ⟨k - m * (m + 1), ?_⟩⟩, ⟨hm.1.1, hmle⟩, trivial⟩
        zify [h2mk, hmk]; ring
      · rintro ⟨i, m⟩ hp
        simp only [S2, Finset.mem_sigma, Finset.mem_filter] at hp
        rw [← hp.2.2]
        congr 1
        have hmk : 2 * m * (m + 1) = 2 * (m * (m + 1)) := by ring
        rw [hmk, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ (by omega)]
  have heven2 : ∀ k : ℕ, PowerSeries.coeff (2 * k) A ≡ threeColorPart k [ZMOD 2] := by
    intro k
    refine (Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) (heven k)).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-(∑ s ∈ (Finset.Icc 1 k).filter (fun s => 2 * s ^ 2 ≤ k),
        threeColorPart (k - 2 * s ^ 2)) -
      (∑ m ∈ (Finset.Icc 1 k).filter (fun m => m * (m + 1) ≤ k),
        threeColorPart (k - m * (m + 1))), by ring⟩
  have hodd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) A ≡
      2 * (∑ r ∈ (Finset.range (k + 1)).filter (fun r => 2 * r * (r + 1) ≤ k),
        threeColorPart (k - 2 * r * (r + 1))) [ZMOD 4] := by
    intro k
    refine (hA_mod4 (2 * k + 1)).trans (modEq_of_eq ?_)
    change PowerSeries.coeff (2 * k + 1) ((1 + 2 * Q1 + 2 * P4) * W2) = _
    simp only [add_mul, one_mul, map_add, mul_assoc,
      show (2 : PowerSeries ℤ) * (Q1 * W2) = PowerSeries.C 2 * (Q1 * W2) from rfl,
      show (2 : PowerSeries ℤ) * (P4 * W2) = PowerSeries.C 2 * (P4 * W2) from rfl,
      PowerSeries.coeff_C_mul]
    have hw0 : PowerSeries.coeff (2 * k + 1) W2 = 0 := by rw [hW2, if_neg (by omega)]
    have hp40 : PowerSeries.coeff (2 * k + 1) (P4 * W2) = 0 := by
      rw [hmul_sum P4 (2 * k + 1)]
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hiodd : ¬(2 ∣ i) := by omega
      have hz : PowerSeries.coeff i P4 = 0 := by
        simp only [P4, PowerSeries.coeff_mk]
        exact Finset.sum_eq_zero fun m _ => if_neg (fun h => hiodd ⟨m * (m + 1), by linarith⟩)
      rw [hz, zero_mul]
    rw [hw0, hp40, zero_add, mul_zero, add_zero]
    congr 1
    rw [hmul_sum Q1 (2 * k + 1)]
    simp only [Q1, PowerSeries.coeff_mk, Finset.sum_mul, Finset.sum_sigma']
    let S3 := ((Finset.range (2 * k + 2)).filter (fun i => 2 ∣ 2 * k + 1 - i)).sigma
      fun i => (Finset.Icc 1 i).filter (fun j => j ^ 2 = i)
    have hflt : (∑ p ∈ ((Finset.range (2 * k + 2)).filter (fun i => 2 ∣ 2 * k + 1 - i)).sigma
        (fun i => Finset.Icc 1 i),
        (if p.2 ^ 2 = p.1 then (1 : ℤ) else 0) * threeColorPart ((2 * k + 1 - p.1) / 2)) =
        ∑ p ∈ S3, threeColorPart ((2 * k + 1 - p.1) / 2) := by
      rw [← Finset.sum_subset (s₁ := S3)
        (fun p hp => by
          simp only [S3, Finset.mem_sigma, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)
        (fun p hp hnp => by
          have hne : p.2 ^ 2 ≠ p.1 := fun heq => hnp (by
            rcases p with ⟨i, j⟩
            simp only [S3, Finset.mem_sigma, Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, hp.2, heq⟩)
          rw [if_neg hne, zero_mul])]
      exact Finset.sum_congr rfl fun p hp => by simp [S3] at hp; simp [hp.2.2]
    rw [hflt]
    refine Finset.sum_bij (fun p _ => p.2 / 2) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at hp ⊢
      have hjodd : Odd j := by
        have : Odd (j ^ 2) := by rw [hp.2.2, Nat.odd_iff]; omega
        exact this.of_dvd_nat ⟨j, sq j⟩
      obtain ⟨r, rfl⟩ := hjodd
      have hr : (2 * r + 1) / 2 = r := by omega
      rw [hr]
      have hsq : (2 * r + 1) ^ 2 = 4 * r * (r + 1) + 1 := by ring
      have : 4 * r * (r + 1) + 1 ≤ 2 * k + 1 := by linarith [hp.2.2, hp.1.1]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      simp only [S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at h₁ h₂
      have ho1 : j₁ % 2 = 1 := Nat.odd_iff.mp
        ((show Odd (j₁ ^ 2) by rw [h₁.2.2, Nat.odd_iff]; omega).of_dvd_nat ⟨j₁, sq j₁⟩)
      have ho2 : j₂ % 2 = 1 := Nat.odd_iff.mp
        ((show Odd (j₂ ^ 2) by rw [h₂.2.2, Nat.odd_iff]; omega).of_dvd_nat ⟨j₂, sq j₂⟩)
      have hj : j₁ = j₂ := by dsimp at heq; omega
      have hi : i₁ = i₂ := by rw [← h₁.2.2, ← h₂.2.2, hj]
      ext <;> simp [hi, hj]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨⟨(2 * r + 1) ^ 2, 2 * r + 1⟩, ?_, by dsimp only; omega⟩
      have hsq : (2 * r + 1) ^ 2 = 4 * r * (r + 1) + 1 := by ring
      have hrk : 2 * r * (r + 1) ≤ k := by linarith [hr.2]
      have hsqle : (2 * r + 1) ^ 2 ≤ 2 * k + 1 := by linarith
      simp only [S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      have hrle : 2 * r + 1 ≤ (2 * r + 1) ^ 2 := by nlinarith
      refine ⟨⟨by omega, ⟨k - 2 * r * (r + 1), ?_⟩⟩, ⟨by omega, hrle⟩, trivial⟩
      have h4le : 4 * r * (r + 1) + 1 ≤ 2 * k + 1 := by linarith
      rw [hsq]; zify [h4le, hrk]; ring
    · rintro ⟨i, j⟩ hp
      simp only [S3, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at hp
      have hjodd : Odd j :=
        (show Odd (j ^ 2) by rw [hp.2.2, Nat.odd_iff]; omega).of_dvd_nat ⟨j, sq j⟩
      obtain ⟨r, rfl⟩ := hjodd
      have hsq : (2 * r + 1) ^ 2 = 4 * r * (r + 1) + 1 := by ring
      rw [show (2 * r + 1) / 2 = r by omega, ← hp.2.2, hsq]
      congr 1
      have hsub : 2 * k + 1 - (4 * r * (r + 1) + 1) = 2 * (k - 2 * r * (r + 1)) := by
        have hrk : 2 * r * (r + 1) ≤ k := by linarith [hp.1.1]
        zify [hrk, show 4 * r * (r + 1) + 1 ≤ 2 * k + 1 by linarith]
        ring
      rw [hsub, Nat.mul_div_cancel_left _ (by omega), mul_assoc]
  have hodd2 : ∀ k : ℕ, 2 ∣ PowerSeries.coeff (2 * k + 1) A := by
    intro k
    have h2 := Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) (hodd k)
    exact Int.modEq_zero_iff_dvd.mp (h2.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 _)))
  exact ⟨hp3_prod, heven, heven2, hodd, hodd2⟩

/-! ### Euler-product exponents and their modulo-4 / modulo-2 congruences -/

private lemma eulerFactor_constantCoeff (k : ℕ) (hk : 1 ≤ k) (e : ℤ) :
    PowerSeries.constantCoeff (eulerFactor k e) = 1 := by
  have hk0 : k ≠ 0 := by omega
  cases e with
  | ofNat m => simp [eulerFactor]
  | negSucc m => simp [eulerFactor, map_pow, PowerSeries.constantCoeff_X, hk0]

private lemma logDeriv_eulerFactor (k : ℕ) (hk : 1 ≤ k) (e : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (logDerivSeries (eulerFactor k e)) =
      if k ∣ n then (k : ℤ) * e else 0 := by
  have hk0 : k ≠ 0 := by omega
  have h1c : PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) = 1 := by
    simp [map_pow, PowerSeries.constantCoeff_X, hk0]
  cases e with
  | ofNat m =>
      let U := PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1
      have hU0 : PowerSeries.constantCoeff U = 1 := by simp [U]
      have hadd : logDerivSeries (1 - PowerSeries.X ^ k) + logDerivSeries U = 0 := by
        rw [← logDerivSeries_mul _ _ h1c hU0,
          PowerSeries.mul_invOfUnit _ 1 (by simpa using h1c)]
        simp [logDerivSeries]
      have hUld : PowerSeries.coeff n (logDerivSeries U) = if k ∣ n then (k : ℤ) else 0 := by
        have hc := congr_arg (PowerSeries.coeff n) hadd
        rw [map_add, logDerivSeries_one_sub_X_pow k hk n hn, map_zero] at hc
        by_cases h : k ∣ n
        · rw [if_pos h] at hc ⊢; linarith
        · rw [if_neg h] at hc ⊢; linarith
      dsimp only [eulerFactor]
      rw [logDerivSeries_pow U hU0 m,
        show (m : PowerSeries ℤ) = PowerSeries.C (m : ℤ) by simp,
        PowerSeries.coeff_C_mul, hUld]
      by_cases h : k ∣ n
      · rw [if_pos h, if_pos h]; simp [Int.ofNat_eq_natCast, mul_comm]
      · simp [h]
  | negSucc m =>
      dsimp only [eulerFactor]
      rw [logDerivSeries_pow _ h1c (m + 1),
        show ((m + 1 : ℕ) : PowerSeries ℤ) = PowerSeries.C ((m + 1 : ℕ) : ℤ) by simp,
        PowerSeries.coeff_C_mul, logDerivSeries_one_sub_X_pow k hk n hn]
      by_cases h : k ∣ n
      · rw [if_pos h, if_pos h]
        rw [show (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega]
        ring
      · simp [h]

private lemma sum_moebius_over_squares_odd (k : ℕ) (hk : 1 ≤ k) :
    Odd (∑ d ∈ k.divisors, if IsSquare d then ArithmeticFunction.moebius (k / d) else 0) := by
  -- The sum equals `(-1)^(Ω(k))` (Liouville's function), hence is always ±1 (in particular odd).
  suffices hpm : (∑ d ∈ k.divisors,
      if IsSquare d then ArithmeticFunction.moebius (k / d) else 0) = 1 ∨
      (∑ d ∈ k.divisors,
        if IsSquare d then ArithmeticFunction.moebius (k / d) else 0) = -1 by
    rcases hpm with h | h <;> rw [h]
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  let g : ArithmeticFunction ℤ := ⟨fun d => if d = 0 then 0 else if IsSquare d then 1 else 0, rfl⟩
  have hg_mult : g.IsMultiplicative := by
    refine ⟨by simp [g], ?_⟩
    intro m n hmn
    by_cases hm0 : m = 0
    · simp [g, hm0]
    · by_cases hn0 : n = 0
      · simp [g, hn0]
      · simp only [g, ArithmeticFunction.coe_mk, Nat.mul_eq_zero, hm0, hn0, or_self, ↓reduceIte]
        have hcop_sq : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
            IsSquare (a * b) → IsSquare a := by
          intro a b ha hb hab ⟨r, hr⟩
          have hr0 : r ≠ 0 := by intro h; subst h; simp [ha, hb] at hr
          have hev : ∀ p : ℕ, Even (a.factorization p) := by
            intro p
            by_cases hpa : p ∈ a.primeFactors
            · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
              have hnd : ¬(p ∣ b) := fun hpb =>
                hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) hpb)
              have hfb : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
              have hfm := congr_arg (fun x : ℕ => x.factorization p) hr
              rw [Nat.factorization_mul ha hb, Nat.factorization_mul hr0 hr0,
                Finsupp.add_apply, Finsupp.add_apply, hfb, add_zero] at hfm
              exact ⟨r.factorization p, hfm⟩
            · rw [Finsupp.notMem_support_iff.mp hpa]; exact Even.zero
          refine ⟨∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2), ?_⟩
          have hpr : (∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2)) ^ 2 =
              ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
            rw [← Finset.prod_pow]
            exact Finset.prod_congr rfl fun p _ => by
              rw [← pow_mul, mul_comm (a.factorization p / 2) 2,
                Nat.mul_div_cancel' (hev p).two_dvd]
          have hpf := Nat.prod_factorization_pow_eq_self ha
          rw [Finsupp.prod, Nat.support_factorization] at hpf
          rw [← sq, hpr, hpf]
        have hiff : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n :=
          ⟨fun hsq => ⟨hcop_sq hm0 hn0 hmn hsq,
              hcop_sq hn0 hm0 hmn.symm (mul_comm m n ▸ hsq)⟩,
            fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨a * b, by rw [ha, hb]; ring⟩⟩
        by_cases h : IsSquare m ∧ IsSquare n
        · simp [hiff.mpr h, h.1, h.2]
        · rw [if_neg (mt hiff.mp h)]
          by_cases hm : IsSquare m
          · have hn : ¬IsSquare n := fun hn => h ⟨hm, hn⟩
            simp [hm, hn]
          · simp [hm]
  have hconv_mult : (g * ArithmeticFunction.moebius).IsMultiplicative :=
    hg_mult.mul ArithmeticFunction.isMultiplicative_moebius
  have heq : (∑ d ∈ k.divisors,
      if IsSquare d then ArithmeticFunction.moebius (k / d) else 0) =
      (g * ArithmeticFunction.moebius) k := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun x y => g x *
      ArithmeticFunction.moebius y]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp only [g, ArithmeticFunction.coe_mk, hd0, ↓reduceIte]
    by_cases h : IsSquare d <;> simp [h]
  have hmf := hconv_mult.multiplicative_factorization
    (g * ArithmeticFunction.moebius) (by omega : k ≠ 0)
  rw [heq, hmf, Finsupp.prod, Nat.support_factorization]
  have hpp : ∀ p ∈ k.primeFactors,
      (g * ArithmeticFunction.moebius) (p ^ k.factorization p) = 1 ∨
        (g * ArithmeticFunction.moebius) (p ^ k.factorization p) = -1 := by
    intro p hpm
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    set e := k.factorization p
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y => g x * ArithmeticFunction.moebius y,
      Nat.divisors_prime_pow hp, Finset.sum_map]
    have hterm : ∀ i ∈ Finset.range (e + 1),
        g (p ^ i) * ArithmeticFunction.moebius (p ^ e / p ^ i) =
          if Even i ∧ e - i ≤ 1 then (-1 : ℤ) ^ (e - i) else 0 := by
      intro i hi
      have hie : i ≤ e := by simp at hi; omega
      have hdiv : p ^ e / p ^ i = p ^ (e - i) := Nat.pow_div hie hp.pos
      have hsq : IsSquare (p ^ i) ↔ Even i := by
        constructor
        · rintro ⟨r, hr⟩
          have hf := congr_arg (fun n : ℕ => n.factorization p) hr
          rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self,
            smul_eq_mul, mul_one,
            Nat.factorization_mul (by intro h0; subst h0; exact pow_ne_zero i hp.ne_zero hr)
              (by intro h0; subst h0; exact pow_ne_zero i hp.ne_zero hr),
            Finsupp.add_apply] at hf
          exact ⟨r.factorization p, hf⟩
        · rintro ⟨r, rfl⟩
          exact ⟨p ^ r, by rw [← pow_add]⟩
      rw [hdiv]
      simp only [g, ArithmeticFunction.coe_mk, pow_ne_zero i hp.ne_zero, ↓reduceIte, hsq]
      by_cases hev : Even i
      · rw [if_pos hev, one_mul]
        rcases hsub : e - i with _ | _ | t
        · simp [pow_zero, hev]
        · simp [pow_one, ArithmeticFunction.moebius_apply_prime hp, hev]
        · rw [if_neg (by omega), ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
            if_neg (by omega)]
      · simp [hev]
    have hsum_eq :
        (∑ i ∈ Finset.range (e + 1),
          g (p ^ i) * ArithmeticFunction.moebius (p ^ e / p ^ i)) =
        ∑ i ∈ Finset.range (e + 1),
          if Even i ∧ e - i ≤ 1 then (-1 : ℤ) ^ (e - i) else 0 :=
      Finset.sum_congr rfl hterm
    change (∑ i ∈ Finset.range (e + 1),
        g (p ^ i) * ArithmeticFunction.moebius (p ^ e / p ^ i)) = 1 ∨
      (∑ i ∈ Finset.range (e + 1),
        g (p ^ i) * ArithmeticFunction.moebius (p ^ e / p ^ i)) = -1
    rw [hsum_eq]
    rcases Nat.even_or_odd e with he | ho
    · left
      rw [Finset.sum_eq_single e ?_ (by simp only [Finset.mem_range]; omega)]
      · simp only [he, Nat.sub_self, Nat.zero_le, and_self, ↓reduceIte, pow_zero]
      · intro i hi hie
        have hlt : i < e := by simp only [Finset.mem_range] at hi; omega
        rw [if_neg]
        rintro ⟨hi_ev, hle1⟩
        obtain ⟨a, ha⟩ := he
        obtain ⟨b, hb⟩ := hi_ev
        omega
    · right
      have he1 : 1 ≤ e := by obtain ⟨r, hr⟩ := ho; omega
      rw [Finset.sum_eq_single (e - 1) ?_ (by simp only [Finset.mem_range]; omega)]
      · have hev1 : Even (e - 1) := by obtain ⟨r, hr⟩ := ho; exact ⟨r, by omega⟩
        simp only [hev1, show e - (e - 1) = 1 by omega, le_refl, and_self, ↓reduceIte, pow_one]
      · intro i hi hie
        have hle : i ≤ e := by simp only [Finset.mem_range] at hi; omega
        rw [if_neg]
        rintro ⟨hi_ev, hle1⟩
        have : i = e := by omega
        subst this
        exact (Nat.not_even_iff_odd.mpr ho) hi_ev
  revert hpp
  refine Finset.induction_on k.primeFactors (by simp) ?_
  intro a t hat ih hpp
  rw [Finset.prod_insert hat]
  rcases hpp a (Finset.mem_insert_self a t) with ha | ha <;>
    rcases ih (fun p hp => hpp p (Finset.mem_insert_of_mem hp)) with ht | ht <;>
    rw [ha, ht] <;> norm_num

private noncomputable def eulerSeq (A : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
      PowerSeries.coeff (n + 1) A -
        PowerSeries.coeff (n + 1)
          (∏ k ∈ (Finset.Icc 1 n).attach,
            eulerFactor k.1
              (have : k.1 < n + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp k.2).2
               eulerSeq A k.1))
termination_by n => n

private lemma eulerSeq_zero (A : PowerSeries ℤ) : eulerSeq A 0 = 0 := by
  rw [eulerSeq]

private lemma eulerSeq_succ (A : PowerSeries ℤ) (n : ℕ) :
    eulerSeq A (n + 1) =
      PowerSeries.coeff (n + 1) A -
        PowerSeries.coeff (n + 1)
          (∏ k ∈ Finset.Icc 1 n, eulerFactor k (eulerSeq A k)) := by
  conv_lhs => rw [eulerSeq]
  congr 2
  exact Finset.prod_attach (Finset.Icc 1 n) (fun k => eulerFactor k (eulerSeq A k))

/-- Exact Euler-product representation `A(x) = ∏_{k ≥ 1} (1 - x^k)^(-e_k)` for OEIS A363574 with
unique integer exponents `e : ℕ → ℤ` (`e 0 = 0`), satisfying `L_A(n) = ∑_{d ∣ n} d * e_d` for all
`n ≥ 1`, `e_k ≡ 2 (mod 4)` for every odd `k ≥ 1`, and `e_{2*u} ≡ 0 (mod 2)` for every odd
`u ≥ 1`. -/
theorem euler_product_exponents (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    ∃! e : ℕ → ℤ,
      (e 0 = 0 ∧ ∀ N d : ℕ, d ≤ N →
        PowerSeries.coeff d A =
          PowerSeries.coeff d (∏ k ∈ Finset.Icc 1 N, eulerFactor k (e k))) ∧
      (∀ n : ℕ, 1 ≤ n → logDerivCoeff A n = ∑ d ∈ n.divisors, (d : ℤ) * e d) ∧
      (∀ k : ℕ, Odd k → e k ≡ 2 [ZMOD 4]) ∧
      (∀ u : ℕ, Odd u → e (2 * u) ≡ 0 [ZMOD 2]) := by
  have hA0 : PowerSeries.constantCoeff A = 1 :=
    constantCoeff_eq_one_of_satisfies theta4_even_coeffs.1 ((satisfiesTheta4Eq_iff A).mp hA)
  -- Low-degree and diagonal coefficients of `eulerFactor n c`.
  have hef_low : ∀ (k : ℕ) (c : ℤ) (i : ℕ), i < k →
      PowerSeries.coeff i (eulerFactor k c) = PowerSeries.coeff i 1 := by
    intro k c i hi
    have hpow_low : ∀ (P : PowerSeries ℤ),
        (∀ j < k, PowerSeries.coeff j P = PowerSeries.coeff j 1) →
        ∀ m j, j < k → PowerSeries.coeff j (P ^ m) = PowerSeries.coeff j 1 := by
      intro P hP m
      induction m with
      | zero => intro _ _; rfl
      | succ r ih =>
          intro j hj
          rw [pow_succ, PowerSeries.coeff_mul]
          trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
              PowerSeries.coeff p.1 (1 : PowerSeries ℤ) * PowerSeries.coeff p.2 (1 : PowerSeries ℤ)
          · refine Finset.sum_congr rfl fun p hp => ?_
            replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            rw [ih p.1 (by omega), hP p.2 (by omega)]
          · rw [← PowerSeries.coeff_mul, mul_one]
    have h1x : ∀ j < k, PowerSeries.coeff j (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) =
        PowerSeries.coeff j 1 := by
      intro j hj
      rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]
    cases c with
    | ofNat m =>
        refine hpow_low _ (fun j hj => ?_) m i hi
        have hc := coeff_invOfUnit_congr (d := j) (fun t ht => h1x t (by omega)) j le_rfl
        have h1i : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
          have := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 rfl; simpa using this
        rwa [h1i] at hc
    | negSucc m =>
        exact hpow_low _ h1x (m + 1) i hi
  have hef_diag : ∀ (k : ℕ), 1 ≤ k → ∀ c : ℤ,
      PowerSeries.coeff k (eulerFactor k c) = c := by
    intro k hk c
    have hk0 : k ≠ 0 := by omega
    have hpow_diag : ∀ (P : PowerSeries ℤ) (a : ℤ),
        (∀ j < k, PowerSeries.coeff j P = PowerSeries.coeff j 1) →
        PowerSeries.coeff k P = a →
        ∀ m : ℕ, PowerSeries.coeff k (P ^ m) = (m : ℤ) * a := by
      intro P a hlow hdiag m
      induction m with
      | zero => simp [PowerSeries.coeff_one, hk0]
      | succ r ih =>
          rw [pow_succ, PowerSeries.coeff_mul]
          have hlowr : ∀ j < k, PowerSeries.coeff j (P ^ r) = PowerSeries.coeff j 1 := by
            clear ih
            induction r with
            | zero => intro _ _; rfl
            | succ t iht =>
                intro j hj
                rw [pow_succ, PowerSeries.coeff_mul]
                trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
                    PowerSeries.coeff p.1 (1 : PowerSeries ℤ) *
                      PowerSeries.coeff p.2 (1 : PowerSeries ℤ)
                · refine Finset.sum_congr rfl fun p hp => ?_
                  replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
                  rw [iht p.1 (by omega), hlow p.2 (by omega)]
                · rw [← PowerSeries.coeff_mul, mul_one]
          have h0k : ((0, k) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
          have hk0m : ((k, 0) : ℕ × ℕ) ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k) := by
            simp [hk0.symm]
          rw [← Finset.add_sum_erase _ _ h0k, ← Finset.add_sum_erase _ _ hk0m]
          have hmid : (∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal k).erase (0, k)).erase (k, 0),
              PowerSeries.coeff p.1 (P ^ r) * PowerSeries.coeff p.2 P) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
            have hp1 : 0 < p.1 ∧ p.1 < k := by
              rcases p with ⟨u, v⟩
              constructor
              · by_contra h
                have hu0 : u = 0 := by omega
                have hvk : v = k := by omega
                exact hp.2.1 (Prod.ext hu0 hvk)
              · by_contra h
                have hvk : v = 0 := by omega
                have huk : u = k := by omega
                exact hp.1 (Prod.ext huk hvk)
            rw [hlowr p.1 hp1.2, PowerSeries.coeff_one, if_neg (by omega), zero_mul]
          rw [hmid, add_zero, hlowr 0 hk, hlow 0 hk, ih, hdiag]
          simp only [PowerSeries.coeff_one, ↓reduceIte, one_mul, mul_one]
          push_cast; ring
    have h1x_low : ∀ j < k, PowerSeries.coeff j (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) =
        PowerSeries.coeff j 1 := fun j hj => by
      rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]
    cases c with
    | ofNat m =>
        let U := PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1
        have hUlow : ∀ j < k, PowerSeries.coeff j U = PowerSeries.coeff j 1 := fun j hj => by
          have hc := coeff_invOfUnit_congr (d := j) (fun t ht => h1x_low t (by omega)) j le_rfl
          have h1i : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
            have := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 rfl; simpa using this
          rwa [h1i] at hc
        have hUk : PowerSeries.coeff k U = 1 := by
          have hc := congr_arg (PowerSeries.coeff k)
            (PowerSeries.mul_invOfUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) 1
              (by simp [map_pow, PowerSeries.constantCoeff_X, hk0]))
          rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
            PowerSeries.coeff_one, if_neg hk0] at hc
          change PowerSeries.coeff k U - PowerSeries.coeff 0 U = 0 at hc
          have : PowerSeries.coeff 0 U = 1 := by simp [U]
          linarith
        simpa [eulerFactor] using hpow_diag U 1 hUlow hUk m
    | negSucc m =>
        have h1xk : PowerSeries.coeff k (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) = -1 := by
          simp [map_sub, PowerSeries.coeff_one, hk0]
        have h := hpow_diag _ (-1) h1x_low h1xk (m + 1)
        dsimp only [eulerFactor]
        rw [h]
        omega
  have hprod_step : ∀ (P : PowerSeries ℤ), PowerSeries.constantCoeff P = 1 →
      ∀ (k : ℕ), 1 ≤ k → ∀ c : ℤ,
        PowerSeries.coeff k (P * eulerFactor k c) = PowerSeries.coeff k P + c := by
    intro P hP k hk c
    have hk0 : k ≠ 0 := by omega
    rw [PowerSeries.coeff_mul]
    have h0k : ((0, k) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
    have hk0m : ((k, 0) : ℕ × ℕ) ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k) := by
      simp [hk0.symm]
    rw [← Finset.add_sum_erase _ _ h0k, ← Finset.add_sum_erase _ _ hk0m]
    have hmid : (∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal k).erase (0, k)).erase (k, 0),
        PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 (eulerFactor k c)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : 0 < p.2 ∧ p.2 < k := by
        rcases p with ⟨u, v⟩
        constructor
        · by_contra h
          have hv0 : v = 0 := by omega
          have huk : u = k := by omega
          exact hp.1 (Prod.ext huk hv0)
        · by_contra h
          have hu0 : u = 0 := by omega
          have hvk : v = k := by omega
          exact hp.2.1 (Prod.ext hu0 hvk)
      rw [hef_low k c p.2 hp2.2, PowerSeries.coeff_one, if_neg (by omega), mul_zero]
    have hp0 : PowerSeries.coeff 0 P = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact hP
    rw [hmid, add_zero, hp0, hef_diag k hk c, hef_low k c 0 hk]
    simp [add_comm]
  have hprod_low : ∀ (P : PowerSeries ℤ) (k : ℕ) (c : ℤ) (d : ℕ), d < k →
      PowerSeries.coeff d (P * eulerFactor k c) = PowerSeries.coeff d P := by
    intro P k c d hd
    rw [PowerSeries.coeff_mul]
    trans ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 (1 : PowerSeries ℤ)
    · refine Finset.sum_congr rfl fun p hp => ?_
      replace hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [hef_low k c p.2 (by omega)]
    · rw [← PowerSeries.coeff_mul, mul_one]
  -- Use the recursive sequence `eSeq = eulerSeq A`.
  let eSeq : ℕ → ℤ := eulerSeq A
  have heprod : ∀ N d : ℕ, d ≤ N →
      PowerSeries.coeff d A =
        PowerSeries.coeff d (∏ k ∈ Finset.Icc 1 N, eulerFactor k (eSeq k)) := by
    intro N
    induction N with
    | zero =>
        intro d hd
        have hd0 : d = 0 := by omega
        subst hd0
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hA0
    | succ n ih =>
        intro d hd
        rw [Finset.prod_Icc_succ_top (Nat.succ_pos n)]
        by_cases hdn : d ≤ n
        · rw [hprod_low _ (n + 1) (eSeq (n + 1)) d (by omega)]
          exact ih d hdn
        · have hdeq : d = n + 1 := by omega
          subst hdeq
          have hpc :
              PowerSeries.constantCoeff (∏ k ∈ Finset.Icc 1 n, eulerFactor k (eSeq k)) = 1 := by
            rw [map_prod]
            exact Finset.prod_eq_one fun k hk =>
              eulerFactor_constantCoeff k (Finset.mem_Icc.mp hk).1 (eSeq k)
          rw [hprod_step _ hpc (n + 1) (Nat.succ_pos n) (eSeq (n + 1))]
          have heval : eSeq (n + 1) = PowerSeries.coeff (n + 1) A -
              PowerSeries.coeff (n + 1) (∏ k ∈ Finset.Icc 1 n, eulerFactor k (eSeq k)) :=
            eulerSeq_succ A n
          rw [heval]
          ring
  have hld_sum : ∀ n : ℕ, 1 ≤ n →
      logDerivCoeff A n = ∑ d ∈ n.divisors, (d : ℤ) * eSeq d := by
    intro n hn
    change PowerSeries.coeff n (logDerivSeries A) = _
    rw [logDerivSeries_congr_trunc (heprod n) n le_rfl,
      logDerivSeries_prod (Finset.Icc 1 n) _
        (fun k hk => eulerFactor_constantCoeff k (Finset.mem_Icc.mp hk).1 (eSeq k)),
      map_sum]
    have ht : ∀ k ∈ Finset.Icc 1 n,
        PowerSeries.coeff n (logDerivSeries (eulerFactor k (eSeq k))) =
          if k ∣ n then (k : ℤ) * eSeq k else 0 :=
      fun k hk => logDeriv_eulerFactor k (Finset.mem_Icc.mp hk).1 (eSeq k) n hn
    rw [Finset.sum_congr rfl ht, ← Finset.sum_filter]
    have hfeq : (Finset.Icc 1 n).filter (fun k => k ∣ n) = n.divisors := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, by omega⟩,
        fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩, h.1⟩⟩
    rw [hfeq]
  -- Moebius inversion: n * eSeq n = ∑_{d ∣ n} μ(n / d) * logDerivCoeff A d for all n ≥ 1.
  have hmoeb : ∀ n : ℕ, 1 ≤ n →
      (n : ℤ) * eSeq n =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * logDerivCoeff A d := by
    let f : ℕ → ℤ := fun m => if m = 0 then 0 else (m : ℤ) * eSeq m
    let g : ℕ → ℤ := fun m => if m = 0 then 0 else logDerivCoeff A m
    have hfg : ∀ m : ℕ, 0 < m → (∑ i ∈ m.divisors, f i) = g m := by
      intro m hm
      simp only [g, hm.ne', ↓reduceIte, hld_sum m hm]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [f, (Nat.pos_of_mem_divisors hi).ne']
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
      (s := {m : ℕ | 0 < m}) (fun _ _ hxy hy => Nat.pos_of_dvd_of_pos hxy hy)).mp
      (fun m hm _ => hfg m hm)
    intro n hn
    have h := hinv n hn hn
    simp only [f, show n ≠ 0 by omega, ↓reduceIte, zsmul_eq_mul, Int.cast_id] at h
    have hanti := Nat.sum_divisorsAntidiagonal' (n := n)
      (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * g y)
    rw [← h, hanti]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp [g, (Nat.pos_of_mem_divisors hd).ne']
  obtain ⟨hld_odd, hld_even⟩ := logDeriv_mod_four_formula A hA
  have he_odd : ∀ k : ℕ, Odd k → eSeq k ≡ 2 [ZMOD 4] := by
    intro k hk
    have hk1 : 1 ≤ k := by obtain ⟨r, rfl⟩ := hk; omega
    have hm := hmoeb k hk1
    have hmod : (k : ℤ) * eSeq k ≡
        2 * ∑ d ∈ k.divisors,
          (if IsSquare d then ArithmeticFunction.moebius (k / d) else 0) [ZMOD 4] := by
      rw [hm, Finset.mul_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun d hd => ?_
      have hd_odd : Odd d := hk.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
      obtain ⟨r, rfl⟩ := hd_odd
      have h4 := (hld_odd r).mul_left (ArithmeticFunction.moebius (k / (2 * r + 1)))
      rw [← Int.modEq_iff_dvd]
      refine h4.trans (modEq_of_eq ?_)
      by_cases h : IsSquare (2 * r + 1)
      · rw [if_pos h, if_pos h, mul_comm]
      · rw [if_neg h, if_neg h, mul_zero, mul_zero]
    obtain ⟨t, ht⟩ := sum_moebius_over_squares_odd k hk1
    have hmod2 : (k : ℤ) * eSeq k ≡ 2 [ZMOD 4] := by
      refine hmod.trans ?_
      rw [ht, Int.modEq_iff_dvd]
      exact ⟨-(t : ℤ), by ring⟩
    obtain ⟨s, rfl⟩ := hk
    rw [Int.modEq_iff_dvd] at hmod2 ⊢
    obtain ⟨q, hq⟩ := hmod2
    have h2e : (2 : ℤ) ∣ eSeq (2 * s + 1) := by
      have : (2 : ℤ) ∣ ((2 * s + 1 : ℕ) : ℤ) * eSeq (2 * s + 1) := ⟨1 - 2 * q, by linarith⟩
      obtain ⟨v, hv⟩ := this
      exact ⟨v - (s : ℤ) * eSeq (2 * s + 1), by push_cast at hv; linarith⟩
    obtain ⟨w, hw⟩ := h2e
    rw [hw] at hq ⊢
    push_cast at hq
    exact ⟨q + (s : ℤ) * w, by linarith⟩
  have he_two_odd : ∀ u : ℕ, Odd u → eSeq (2 * u) ≡ 0 [ZMOD 2] := by
    intro u hu
    have hu1 : 1 ≤ u := by obtain ⟨r, rfl⟩ := hu; omega
    have hm := hmoeb (2 * u) (by omega)
    -- Split divisors of 2*u into {d : d ∣ u} and {2*d : d ∣ u}.
    have hdiv2 : (2 * u).divisors = u.divisors ∪ u.divisors.image (2 * ·) := by
      ext x
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      have hu2 : ¬(2 ∣ u) := by obtain ⟨r, rfl⟩ := hu; omega
      constructor
      · rintro ⟨hx, _⟩
        by_cases h2 : 2 ∣ x
        · obtain ⟨d, rfl⟩ := h2
          exact Or.inr ⟨d, ⟨(mul_dvd_mul_iff_left (by omega)).mp hx, by omega⟩, rfl⟩
        · have hcop : Nat.Coprime x 2 :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
          exact Or.inl ⟨hcop.dvd_of_dvd_mul_left hx, by omega⟩
      · rintro (⟨hx, _⟩ | ⟨d, ⟨hd, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hx 2, by omega⟩
        · exact ⟨mul_dvd_mul_left 2 hd, by omega⟩
    have hdj : Disjoint u.divisors (u.divisors.image (2 * ·)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Nat.mem_divisors]
      rintro _ ⟨hx, _⟩ ⟨d, _, rfl⟩
      have : Odd (2 * d) := hu.of_dvd_nat hx
      obtain ⟨r, hr⟩ := this; omega
    rw [hdiv2, Finset.sum_union hdj,
      Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib] at hm
    have h4 : (4 : ℤ) ∣ ((2 * u : ℕ) : ℤ) * eSeq (2 * u) := by
      rw [hm]
      refine Finset.dvd_sum fun d hd => ?_
      have hdu : d ∣ u := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hd_odd : Odd d := hu.of_dvd_nat hdu
      have hq_odd : Odd (u / d) := by
        have : d * (u / d) = u := Nat.mul_div_cancel' hdu
        exact hu.of_dvd_nat ⟨d, by linarith⟩
      have hmu2 : ArithmeticFunction.moebius (2 * u / d) =
          -ArithmeticFunction.moebius (u / d) := by
        have hdiv : 2 * u / d = 2 * (u / d) := Nat.mul_div_assoc 2 hdu
        have hcop : Nat.Coprime 2 (u / d) :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by obtain ⟨r, hr⟩ := hq_odd; omega)
        rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul]
      have hdiv2d : 2 * u / (2 * d) = u / d := Nat.mul_div_mul_left u d (by omega)
      rw [hmu2, hdiv2d,
        show -ArithmeticFunction.moebius (u / d) * logDerivCoeff A d +
            ArithmeticFunction.moebius (u / d) * logDerivCoeff A (2 * d) =
          ArithmeticFunction.moebius (u / d) * (logDerivCoeff A (2 * d) - logDerivCoeff A d) by
          ring]
      refine dvd_mul_of_dvd_right ?_ _
      -- For odd d: logDerivCoeff A (2*d) ≡ logDerivCoeff A d [ZMOD 4].
      have hpar : Odd (ArithmeticFunction.sigma 1 d) ↔ IsSquare d := by
        rw [sigma_one_odd_iff d hd1]
        constructor
        · rintro (⟨k, _, rfl⟩ | ⟨k, _, heq⟩)
          · exact ⟨k, sq k⟩
          · obtain ⟨r, hr⟩ := hd_odd; omega
        · rintro ⟨k, rfl⟩
          exact Or.inl ⟨k, by nlinarith, (sq k).symm⟩
      obtain ⟨r, rfl⟩ := hd_odd
      have h1 := hld_odd r
      have h2 : logDerivCoeff A (2 * (2 * r + 1)) ≡
          (if IsSquare (2 * r + 1) then 2 else 0) [ZMOD 4] := by
        refine (hld_even (2 * r + 1) hd1).trans ?_
        by_cases hsq : IsSquare (2 * r + 1)
        · rw [if_pos hsq]
          obtain ⟨t, ht⟩ := hpar.mpr hsq
          rw [ht, Int.modEq_iff_dvd]
          exact ⟨-(t : ℤ), by push_cast; ring⟩
        · rw [if_neg hsq]
          have hev : Even (ArithmeticFunction.sigma 1 (2 * r + 1)) :=
            Nat.not_odd_iff_even.mp (mt hpar.mp hsq)
          obtain ⟨t, ht⟩ := hev
          rw [ht, Int.modEq_iff_dvd]
          exact ⟨-(t : ℤ), by push_cast; ring⟩
      exact Int.modEq_iff_dvd.mp (h1.trans h2.symm)
    obtain ⟨t, ht⟩ := h4
    have h2u : (2 : ℤ) ∣ (u : ℤ) * eSeq (2 * u) := ⟨t, by push_cast at ht; linarith⟩
    obtain ⟨r, rfl⟩ := hu
    obtain ⟨v, hv⟩ := h2u
    rw [Int.modEq_zero_iff_dvd]
    exact ⟨v - (r : ℤ) * eSeq (2 * (2 * r + 1)), by push_cast at hv; linarith⟩
  refine ⟨eSeq, ⟨⟨eulerSeq_zero A, heprod⟩, hld_sum, he_odd, he_two_odd⟩, ?_⟩
  rintro e' ⟨⟨he'0, he'prod⟩, _, _, _⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => exact he'0.trans (eulerSeq_zero A).symm
      | succ r =>
          have h1 := heprod (r + 1) (r + 1) le_rfl
          have h2 := he'prod (r + 1) (r + 1) le_rfl
          rw [Finset.prod_Icc_succ_top (Nat.succ_pos r)] at h1 h2
          have hsame : (∏ k ∈ Finset.Icc 1 r, eulerFactor k (e' k)) =
              ∏ k ∈ Finset.Icc 1 r, eulerFactor k (eSeq k) :=
            Finset.prod_congr rfl fun k hk => by rw [ih k (by simp at hk; omega)]
          rw [hsame] at h2
          have hpc : PowerSeries.constantCoeff
              (∏ k ∈ Finset.Icc 1 r, eulerFactor k (eSeq k)) = 1 := by
            rw [map_prod]
            exact Finset.prod_eq_one fun k hk =>
              eulerFactor_constantCoeff k (Finset.mem_Icc.mp hk).1 (eSeq k)
          rw [hprod_step _ hpc (r + 1) (Nat.succ_pos r)] at h1 h2
          linarith

/-- Universal 4-adic deformation theorem: for every `H ∈ ℤ[[x]]` with `H(0) = 0` and the OEIS
A363574 solution `A`, the deformed equation
`θ_4(x) + 4 * H(x) = ∑_{n ∈ ℤ} x^n * (2 * B(x) - x^n)^(n-1)`
has a unique solution `B ∈ ℤ[[x]]`, which satisfies `B(x) * J(x^2) ≡ R(x) + 2 * H(x) (mod 4)` and
`L_B(n) ≡ L_A(n) + 2 * n * [x^n] H(x) (mod 4)` for all `n ≥ 1`. Consequently `L_B(n) ≡ 0 (mod 2)`
and `L_B(2*m) ≡ L_A(2*m) (mod 4)` always hold, and full modulo-4 invariance `L_B ≡ L_A (mod 4)`
holds if and only if `2 ∣ [x^(2*r + 1)] H(x)` for every `r ≥ 0`. -/
theorem four_adic_deformation_theorem (A H : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A)
    (hH : PowerSeries.constantCoeff H = 0) :
    (∃! B : PowerSeries ℤ, SatisfiesBilateralEq (theta4Series + 4 * H) B) ∧
      ∀ B : PowerSeries ℤ, SatisfiesBilateralEq (theta4Series + 4 * H) B →
        (∀ d : ℕ, PowerSeries.coeff d (B * stretchSeries 2 jacobiCube) ≡
          PowerSeries.coeff d (modFourRemainder + 2 * H) [ZMOD 4]) ∧
        (∀ n : ℕ, 1 ≤ n →
          logDerivCoeff B n ≡ logDerivCoeff A n + 2 * (n : ℤ) * PowerSeries.coeff n H [ZMOD 4]) ∧
        (∀ n : ℕ, 1 ≤ n → logDerivCoeff B n ≡ 0 [ZMOD 2]) ∧
        (∀ m : ℕ, 1 ≤ m → logDerivCoeff B (2 * m) ≡ logDerivCoeff A (2 * m) [ZMOD 4]) ∧
        ((∀ n : ℕ, 1 ≤ n → logDerivCoeff B n ≡ logDerivCoeff A n [ZMOD 4]) ↔
          ∀ r : ℕ, 2 ∣ PowerSeries.coeff (2 * r + 1) H) := by
  have hF0 : PowerSeries.constantCoeff (theta4Series + 4 * H) = 1 := by
    simp [theta4_even_coeffs.1, hH]
  have hFev : ∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d (theta4Series + 4 * H) := by
    intro d hd
    rw [map_add, show (4 : PowerSeries ℤ) = PowerSeries.C 4 by simp, PowerSeries.coeff_C_mul]
    exact dvd_add (theta4_even_coeffs.2 d hd)
      (dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (dvd_mul_right 4 _))
  refine ⟨(existsUnique_bilateral_solution_iff _).2 hF0 hFev, ?_⟩
  intro B hB
  have hAsol : SatisfiesBilateralEq (theta4Series + 4 * 0) A := by
    simpa using (satisfiesTheta4Eq_iff A).mp hA
  have hshift : ∀ n : ℕ, 1 ≤ n →
      logDerivCoeff B n ≡ logDerivCoeff A n + 2 * (n : ℤ) * PowerSeries.coeff n H [ZMOD 4] := by
    intro n hn
    have hB4 := deformation_logDeriv_mod_four H B hH hB n hn
    have hA4 := deformation_logDeriv_mod_four 0 A (map_zero _) hAsol n hn
    simp only [map_zero, mul_zero, add_zero] at hA4
    exact hB4.trans (hA4.symm.add_right _)
  have hmod2 : ∀ n : ℕ, 1 ≤ n → logDerivCoeff B n ≡ 0 [ZMOD 2] := by
    intro n hn
    have h2 := Int.ModEq.of_dvd (by norm_num : (2 : ℤ) ∣ 4) (hshift n hn)
    have hA2 := (logDerivCoeff_mod_two_and_four A hA n hn).1
    refine h2.trans ?_
    have h2H : 2 * (n : ℤ) * PowerSeries.coeff n H ≡ 0 [ZMOD 2] :=
      Int.modEq_zero_iff_dvd.mpr ⟨(n : ℤ) * PowerSeries.coeff n H, by ring⟩
    simpa using hA2.add h2H
  have heven : ∀ m : ℕ, 1 ≤ m → logDerivCoeff B (2 * m) ≡ logDerivCoeff A (2 * m) [ZMOD 4] := by
    intro m hm
    refine (hshift (2 * m) (by omega)).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-(m : ℤ) * PowerSeries.coeff (2 * m) H, by push_cast; ring⟩
  have hinv_iff : (∀ n : ℕ, 1 ≤ n → logDerivCoeff B n ≡ logDerivCoeff A n [ZMOD 4]) ↔
      ∀ r : ℕ, 2 ∣ PowerSeries.coeff (2 * r + 1) H := by
    constructor
    · intro hall r
      have h1 := (hshift (2 * r + 1) (by omega)).symm.trans (hall (2 * r + 1) (by omega))
      rw [Int.modEq_iff_dvd] at h1
      obtain ⟨t, ht⟩ := h1
      have h2m : (2 : ℤ) ∣ ((2 * r + 1 : ℕ) : ℤ) * PowerSeries.coeff (2 * r + 1) H :=
        ⟨-t, by linarith⟩
      obtain ⟨v, hv⟩ := h2m
      exact ⟨v - (r : ℤ) * PowerSeries.coeff (2 * r + 1) H, by push_cast at hv; linarith⟩
    · intro hodd n hn
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨r, rfl⟩
      · rw [show m + m = 2 * m by ring]
        exact heven m (by omega)
      · obtain ⟨t, ht⟩ := hodd r
        refine (hshift (2 * r + 1) hn).trans ?_
        rw [ht, Int.modEq_iff_dvd]
        exact ⟨-((2 * r + 1 : ℕ) : ℤ) * t, by ring⟩
  exact ⟨(deformation_master_congruences H B hH hB).2, hshift, hmod2, heven, hinv_iff⟩

/-- Jacobi-`θ_3` bilateral analogue: there exists a unique `A_3 ∈ ℤ[[x]]` satisfying
`θ_3(x) = ∑_{n ∈ ℤ} x^n * (2 * A_3(x) - x^n)^(n - 1)` formally in `LaurentSeries ℚ`, and for every
`n ≥ 1` the coefficient `[x^n / n] log(A_3(x))` is an integer `m` satisfying `m ≡ 0 (mod 2)` and
(`m ≡ 2 (mod 4)` iff `n = 2 * r^2` or `n = 4 * r^2` for some `r ≥ 1`). -/
theorem theta3_bilateral_conjectures :
    (∃! A3 : PowerSeries ℤ, SatisfiesTheta3Eq A3) ∧
      ∀ A3 : PowerSeries ℤ, SatisfiesTheta3Eq A3 → ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℤ, (m : ℚ) = (n : ℚ) * formalLogCoeff A3 n ∧
          m ≡ 0 [ZMOD 2] ∧
          (m ≡ 2 [ZMOD 4] ↔ (∃ r : ℕ, 1 ≤ r ∧ n = 2 * r ^ 2) ∨ ∃ r : ℕ, 1 ≤ r ∧ n = 4 * r ^ 2) := by
  let H : PowerSeries ℤ := PowerSeries.mk fun d =>
    if Odd d ∧ IsSquare d then 1 else 0
  have hH0 : PowerSeries.constantCoeff H = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [H]
  have hth3 : theta3Series = theta4Series + 4 * H := by
    ext d
    rw [map_add, show (4 : PowerSeries ℤ) = PowerSeries.C 4 by simp, PowerSeries.coeff_C_mul]
    simp only [theta3Series, theta4Series, H, PowerSeries.coeff_mk]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · simp only [if_neg hd0]
      by_cases hsq : IsSquare d
      · obtain ⟨k, rfl⟩ := hsq
        have hk1 : 1 ≤ k := by
          cases k with
          | zero => simp at hd0
          | succ t => omega
        have hkn : k ≤ k * k := Nat.le_mul_self k
        have hs1 : (∑ j ∈ Finset.Icc 1 (k * k), if j ^ 2 = k * k then (2 : ℤ) else 0) = 2 := by
          rw [Finset.sum_eq_single k (fun j _ hj => if_neg (by intro h; apply hj; nlinarith))
            (fun h => absurd (Finset.mem_Icc.mpr ⟨hk1, hkn⟩) h), if_pos (sq k)]
        have hs2 : (∑ j ∈ Finset.Icc 1 (k * k),
            if j ^ 2 = k * k then 2 * (-1 : ℤ) ^ j else 0) = 2 * (-1 : ℤ) ^ k := by
          rw [Finset.sum_eq_single k (fun j _ hj => if_neg (by intro h; apply hj; nlinarith))
            (fun h => absurd (Finset.mem_Icc.mpr ⟨hk1, hkn⟩) h), if_pos (sq k)]
        rw [hs1, hs2]
        rcases Nat.even_or_odd k with hk | hk
        · have hno : ¬Odd (k * k) := Nat.not_odd_iff_even.mpr (hk.mul_right k)
          simp [hk.neg_one_pow, hno]
        · have ho : Odd (k * k) := hk.mul hk
          have hsq' : IsSquare (k * k) := ⟨k, rfl⟩
          simp [hk.neg_one_pow, ho, hsq']
      · have hs1 : (∑ j ∈ Finset.Icc 1 d, if j ^ 2 = d then (2 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg (fun h => hsq ⟨j, by rw [← h, sq]⟩)
        have hs2 : (∑ j ∈ Finset.Icc 1 d, if j ^ 2 = d then 2 * (-1 : ℤ) ^ j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg (fun h => hsq ⟨j, by rw [← h, sq]⟩)
        simp [hs1, hs2, hsq]
  obtain ⟨A, hA, _⟩ := hanna_a363574_conjectures.1
  obtain ⟨hexu, hdef⟩ := four_adic_deformation_theorem A H hA hH0
  refine ⟨?_, ?_⟩
  · simp_rw [satisfiesTheta3Eq_iff, hth3]
    exact hexu
  · intro A3 hA3 n hn
    have hsol : SatisfiesBilateralEq (theta4Series + 4 * H) A3 := by
      rw [← hth3]; exact (satisfiesTheta3Eq_iff A3).mp hA3
    have hA30 : PowerSeries.constantCoeff A3 = 1 :=
      constantCoeff_eq_one_of_satisfies (by simp [theta4_even_coeffs.1, hH0]) hsol
    obtain ⟨_, hshift, hmod2, heven, _⟩ := hdef A3 hsol
    refine ⟨logDerivCoeff A3 n, formalLogCoeff_eq_logDerivCoeff A3 hA30 n hn, hmod2 n hn, ?_⟩
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨s, rfl⟩
    · rw [show m + m = 2 * m by ring]
      have hm1 : 1 ≤ m := by omega
      have heq4 := heven m hm1
      have hiff : logDerivCoeff A3 (2 * m) ≡ 2 [ZMOD 4] ↔
          logDerivCoeff A (2 * m) ≡ 2 [ZMOD 4] :=
        ⟨fun h => heq4.symm.trans h, fun h => heq4.trans h⟩
      rw [hiff, (logDerivCoeff_mod_two_and_four A hA (2 * m) (by omega)).2]
      constructor
      · rintro (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩)
        · have hk2 : Even k := (Nat.even_pow.mp (show Even (k ^ 2) from ⟨m, by omega⟩)).1
          obtain ⟨r, rfl⟩ := hk2
          exact Or.inr ⟨r, by omega, by linarith [show (r + r) ^ 2 = 4 * r ^ 2 by ring]⟩
        · exact Or.inl ⟨k, hk, heq⟩
      · rintro (⟨r, hr, heq⟩ | ⟨r, hr, heq⟩)
        · exact Or.inr ⟨r, hr, heq⟩
        · exact Or.inl ⟨2 * r, by omega, by linarith [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]⟩
    · have h0 : logDerivCoeff A3 (2 * s + 1) ≡ 0 [ZMOD 4] := by
        refine (hshift (2 * s + 1) hn).trans ?_
        have hAodd := (logDeriv_mod_four_formula A hA).1 s
        refine (hAodd.add_right _).trans ?_
        have ho : Odd (2 * s + 1) := ⟨s, rfl⟩
        simp only [H, PowerSeries.coeff_mk, ho, true_and]
        by_cases hsq : IsSquare (2 * s + 1)
        · rw [if_pos hsq, if_pos hsq, mul_one, Int.modEq_iff_dvd]
          exact ⟨-((s : ℤ) + 1), by push_cast; ring⟩
        · simp [hsq]
      have hfalse1 : ¬(logDerivCoeff A3 (2 * s + 1) ≡ 2 [ZMOD 4]) := fun h =>
        absurd (h0.symm.trans h) (by norm_num [Int.ModEq])
      have hfalse2 : ¬((∃ r : ℕ, 1 ≤ r ∧ 2 * s + 1 = 2 * r ^ 2) ∨
          ∃ r : ℕ, 1 ≤ r ∧ 2 * s + 1 = 4 * r ^ 2) := by
        rintro (⟨r, _, hr⟩ | ⟨r, _, hr⟩) <;> omega
      exact iff_of_false hfalse1 hfalse2

end OeisA363574

end
