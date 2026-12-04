module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace OeisA363574

noncomputable def laurentX : LaurentSeries ℚ :=
  HahnSeries.single 1 1

noncomputable def toLaurentQ (A : PowerSeries ℤ) : LaurentSeries ℚ :=
  ((PowerSeries.map (Int.castRingHom ℚ) A : PowerSeries ℚ) : LaurentSeries ℚ)

def HasFormalBilateralSum (f : ℤ → LaurentSeries ℚ) (S : LaurentSeries ℚ) : Prop :=
  ∀ k : ℤ, ∃ F : Finset ℤ,
    (∀ n : ℤ, n ∉ F → (f n).coeff k = 0) ∧ (∑ n ∈ F, (f n).coeff k) = S.coeff k

noncomputable def theta4Term (n : ℤ) : LaurentSeries ℚ :=
  (-1 : ℚ) ^ n * laurentX ^ (n ^ 2)

noncomputable def theta3Term (n : ℤ) : LaurentSeries ℚ :=
  laurentX ^ (n ^ 2)

noncomputable def bilateralSummand (A : PowerSeries ℤ) (n : ℤ) : LaurentSeries ℚ :=
  laurentX ^ n * (2 * toLaurentQ A - laurentX ^ n) ^ (n - 1)

def SatisfiesBilateralEq (F A : PowerSeries ℤ) : Prop :=
  HasFormalBilateralSum (bilateralSummand A) (toLaurentQ F)

def SatisfiesTheta4Eq (A : PowerSeries ℤ) : Prop :=
  ∃ S : LaurentSeries ℚ,
    HasFormalBilateralSum theta4Term S ∧ HasFormalBilateralSum (bilateralSummand A) S

def SatisfiesTheta3Eq (A : PowerSeries ℤ) : Prop :=
  ∃ S : LaurentSeries ℚ,
    HasFormalBilateralSum theta3Term S ∧ HasFormalBilateralSum (bilateralSummand A) S

noncomputable def formalLogCoeff (A : PowerSeries ℤ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n,
    (-1 : ℚ) ^ (k - 1) / (k : ℚ) *
      PowerSeries.coeff n ((PowerSeries.map (Int.castRingHom ℚ) A - 1) ^ k)

noncomputable def formalExpQ (L : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), (1 / (k.factorial : ℚ)) * PowerSeries.coeff n (L ^ k)

def SatisfiesA363568Eq (L : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff L = 0 ∧
    ∃ S : LaurentSeries ℚ,
      HasFormalBilateralSum theta4Term S ∧
        HasFormalBilateralSum
          (fun n : ℤ =>
            laurentX ^ n * (2 * (formalExpQ L : LaurentSeries ℚ) - laurentX ^ n) ^ (n - 1))
          S

def IsSquareOrTwiceSquare (n : ℕ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ n = k ^ 2) ∨ ∃ k : ℕ, 1 ≤ k ∧ n = 2 * k ^ 2

noncomputable def theta4Series : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    if d = 0 then 1
    else ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 * (-1 : ℤ) ^ k else 0

noncomputable def theta3Series : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    if d = 0 then 1
    else ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then 2 else 0

noncomputable def jacobiCube : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ m ∈ Finset.range (d + 1),
      if m * (m + 1) / 2 = d then (-1 : ℤ) ^ m * (2 * (m : ℤ) + 1) else 0

noncomputable def gaussPsi : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ m ∈ Finset.range (d + 1), if m * (m + 1) / 2 = d then 1 else 0

noncomputable def stretchSeries (s : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if s ∣ d then PowerSeries.coeff (d / s) f else 0

noncomputable def modFourRemainder : PowerSeries ℤ :=
  1 + 2 * PowerSeries.mk (fun d => ∑ k ∈ Finset.Icc 1 d, if k ^ 2 = d then (1 : ℤ) else 0) +
    2 * PowerSeries.mk (fun d => ∑ m ∈ Finset.Icc 1 d, if 2 * m * (m + 1) = d then (1 : ℤ) else 0)

noncomputable def logDerivCoeff (A : PowerSeries ℤ) (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (PowerSeries.X * PowerSeries.derivative ℤ A * PowerSeries.invOfUnit A 1)

noncomputable def threeColorPart (k : ℕ) : ℤ :=
  PowerSeries.coeff k (PowerSeries.invOfUnit jacobiCube 1)

noncomputable def eulerFactor (k : ℕ) (e : ℤ) : PowerSeries ℤ :=
  match e with
  | Int.ofNat m => PowerSeries.invOfUnit (1 - PowerSeries.X ^ k) 1 ^ m
  | Int.negSucc m => (1 - PowerSeries.X ^ k) ^ (m + 1)

theorem bilateral_vanishing_identity (B : PowerSeries ℚ) :
    HasFormalBilateralSum
      (fun n : ℤ => laurentX ^ n * ((B : LaurentSeries ℚ) - laurentX ^ n) ^ n) 0 := by
  sorry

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
  sorry

theorem bilateral_mod_eight (A : PowerSeries ℤ) (hA : PowerSeries.constantCoeff A = 1) :
    ∃ S : PowerSeries ℤ, SatisfiesBilateralEq S A ∧
      ∀ d : ℕ, PowerSeries.coeff d S ≡
        PowerSeries.coeff d
          (-theta4Series - 2 * A * stretchSeries 2 jacobiCube +
            4 * A ^ 2 * stretchSeries 8 gaussPsi) [ZMOD 8] := by
  sorry

theorem existsUnique_bilateral_solution_iff (F : PowerSeries ℤ) :
    ((∃ A : PowerSeries ℤ, PowerSeries.constantCoeff A = 1 ∧ SatisfiesBilateralEq F A) ↔
      PowerSeries.constantCoeff F = 1 ∧ ∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d F) ∧
    (PowerSeries.constantCoeff F = 1 → (∀ d : ℕ, 1 ≤ d → 2 ∣ PowerSeries.coeff d F) →
      ∃! A : PowerSeries ℤ, SatisfiesBilateralEq F A) := by
  sorry

theorem master_congruences_mod_two_and_four (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    (∀ d : ℕ, PowerSeries.coeff d (A * stretchSeries 2 gaussPsi) ≡
      PowerSeries.coeff d 1 [ZMOD 2]) ∧
    (∀ d : ℕ, PowerSeries.coeff d (A * stretchSeries 2 jacobiCube) ≡
      PowerSeries.coeff d modFourRemainder [ZMOD 4]) := by
  sorry

theorem jacobi_cube_product_identity (N d : ℕ) (hd : d < N) :
    PowerSeries.coeff d (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) ^ 3) =
      PowerSeries.coeff d jacobiCube := by
  sorry

theorem gauss_psi_product_identity (N d : ℕ) (hd : d ≤ N) :
    PowerSeries.coeff d
        ((∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ k)) * gaussPsi) =
      PowerSeries.coeff d
        (∏ k ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) ^ 2) := by
  sorry

theorem jacobi_theta4_product_identity (N d : ℕ) (hd : d < 2 * N) :
    PowerSeries.coeff d
        (∏ k ∈ Finset.Icc 1 N,
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * k - 1)) ^ 2) =
      PowerSeries.coeff d theta4Series := by
  sorry

theorem logDeriv_mod_four_formula (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    (∀ r : ℕ, logDerivCoeff A (2 * r + 1) ≡
      (if IsSquare (2 * r + 1) then 2 else 0) [ZMOD 4]) ∧
    (∀ m : ℕ, 1 ≤ m → logDerivCoeff A (2 * m) ≡
      2 * (ArithmeticFunction.sigma 1 m : ℤ) [ZMOD 4]) := by
  sorry

theorem hanna_a363574_conjectures :
    (∃! A : PowerSeries ℤ, SatisfiesTheta4Eq A) ∧
      ∀ A : PowerSeries ℤ, SatisfiesTheta4Eq A → ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℤ, (m : ℚ) = (n : ℚ) * formalLogCoeff A n ∧
          m ≡ 0 [ZMOD 2] ∧ (m ≡ 2 [ZMOD 4] ↔ IsSquareOrTwiceSquare n) := by
  sorry

theorem hanna_a363568_conjectures :
    (∃! L : PowerSeries ℚ, SatisfiesA363568Eq L) ∧
      ∀ L : PowerSeries ℚ, SatisfiesA363568Eq L → ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℤ, (m : ℚ) = (n : ℚ) * PowerSeries.coeff n L ∧
          m ≡ 0 [ZMOD 2] ∧ (m ≡ 2 [ZMOD 4] ↔ IsSquareOrTwiceSquare n) := by
  sorry

theorem initial_terms_a363574_and_a363568 (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    PowerSeries.coeff 0 A = 1 ∧ PowerSeries.coeff 1 A = 2 ∧
      PowerSeries.coeff 2 A = 11 ∧ PowerSeries.coeff 3 A = 70 ∧
      logDerivCoeff A 1 = 2 ∧ logDerivCoeff A 2 = 18 ∧ logDerivCoeff A 3 = 152 := by
  sorry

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
  sorry

theorem euler_product_exponents (A : PowerSeries ℤ) (hA : SatisfiesTheta4Eq A) :
    ∃! e : ℕ → ℤ,
      (e 0 = 0 ∧ ∀ N d : ℕ, d ≤ N →
        PowerSeries.coeff d A =
          PowerSeries.coeff d (∏ k ∈ Finset.Icc 1 N, eulerFactor k (e k))) ∧
      (∀ n : ℕ, 1 ≤ n → logDerivCoeff A n = ∑ d ∈ n.divisors, (d : ℤ) * e d) ∧
      (∀ k : ℕ, Odd k → e k ≡ 2 [ZMOD 4]) ∧
      (∀ u : ℕ, Odd u → e (2 * u) ≡ 0 [ZMOD 2]) := by
  sorry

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
  sorry

theorem theta3_bilateral_conjectures :
    (∃! A3 : PowerSeries ℤ, SatisfiesTheta3Eq A3) ∧
      ∀ A3 : PowerSeries ℤ, SatisfiesTheta3Eq A3 → ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℤ, (m : ℚ) = (n : ℚ) * formalLogCoeff A3 n ∧
          m ≡ 0 [ZMOD 2] ∧
          (m ≡ 2 [ZMOD 4] ↔ (∃ r : ℕ, 1 ≤ r ∧ n = 2 * r ^ 2) ∨ ∃ r : ℕ, 1 ≤ r ∧ n = 4 * r ^ 2) := by
  sorry

end OeisA363574

end
