import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Order.Basic

/-!
# Algebraic and Linear-Programming Certification for the Double Spectral Large Sieve

This module certifies in Lean 4 (Mathlib, zero `sorry`, standard axioms only):
1. **Automatic congruence compatibility** (`compatibilidade_automatica_z_delta`,
   `compatibilidade_dividida_g1_g2`): the exact polynomial identity over `ℤ` showing that
   the `a`-independent congruences `d₀ δ ∣ (z l₁ - g₂ l₂)` and `d₀ δ' ∣ (z l₁' - g₂ l₂')`
   automatically enforce `d₀ δ δ' ∣ (z Δ̃₁ - g₂ Δ̃₂)` for every quadruple `(a₁, a₂, a₁', a₂')`.
2. **Exact Stratum I injectivity** (`injetividade_estrato_I`): for pairwise coprime
   `l₁, l₂, l₁', l₂' > A > 0` coprime to `δ, δ'`, the map `(a₁, a₂, a₁', a₂') ↦ Δ̃₁(a)`
   is strictly injective on `(A, 2A]⁴` (and `[A, 2A)⁴`).
3. **Exact dyadic LP dominance over all non-generic blocks** (`dominancia_bloco_puro_L2_regiaoA`,
   `dominancia_bloco_puro_L2_regiaoB`, `dominancia_bloco_beta_inf`, `dominancia_bloco_weil_selberg`):
   for `0 ≤ d₀ ≤ d`, `g₀, g₁, g₂ ≥ 0`, `g₀ + g₁ + d ≤ u`, `g₂ ≤ u`, certifying both
   Theorem 1.1 (unweighted `w ≡ 1`, pure `ℓ²` in `α, β`), Theorem 1.2 (bounded `β`),
   and Theorem 1.3 (Weil small-`A` bound at `θ = 1/4`).
4. **Exact rational exponents** (`expoentes_principais_certificados`):
   `25/164`, `25/328`, `164/303`, `6/11`, `1/24`, `467/303`, `1075/39859`, and Fouvry transitions.
-/

namespace DoubleLargeSieveKloosterman

def tildeDelta1 (δ δ' l1 l2 l1' l2' a1 a2 a1' a2' : ℤ) : ℤ :=
  δ * l1' * l2' * (a1 * l1 - a2 * l2) - δ' * l1 * l2 * (a1' * l1' - a2' * l2')

def tildeDelta2 (δ δ' l1 l2 l1' l2' a1 a2 a1' a2' : ℤ) : ℤ :=
  δ * (l2' ^ 2) * (a1 * l1 - a2 * l2) - δ' * (l2 ^ 2) * (a1' * l1' - a2' * l2')

theorem compatibilidade_automatica_z_delta
    (d0 δ δ' g2 z l1 l2 l1' l2' a1 a2 a1' a2' : ℤ)
    (h1 : (d0 * δ) ∣ (z * l1 - g2 * l2))
    (h2 : (d0 * δ') ∣ (z * l1' - g2 * l2')) :
    (d0 * δ * δ') ∣
      (z * tildeDelta1 δ δ' l1 l2 l1' l2' a1 a2 a1' a2' -
       g2 * tildeDelta2 δ δ' l1 l2 l1' l2' a1 a2 a1' a2') := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨u', hu'⟩
  refine ⟨l2' * u' * (a1 * l1 - a2 * l2) - l2 * u * (a1' * l1' - a2' * l2'), ?_⟩
  have h_id :
      z * tildeDelta1 δ δ' l1 l2 l1' l2' a1 a2 a1' a2' -
        g2 * tildeDelta2 δ δ' l1 l2 l1' l2' a1 a2 a1' a2' =
      δ * l2' * (z * l1' - g2 * l2') * (a1 * l1 - a2 * l2) -
        δ' * l2 * (z * l1 - g2 * l2) * (a1' * l1' - a2' * l2') := by
    unfold tildeDelta1 tildeDelta2
    ring
  rw [h_id, hu, hu']
  ring

theorem compatibilidade_dividida_g1_g2
    (d0 δ δ' g1 g2 z l1 l2 l1' l2' a1 a2 a1' a2' Δ1 Δ2 : ℤ)
    (hcop : IsCoprime (g1 * g2) (d0 * δ * δ'))
    (hD1 : tildeDelta1 δ δ' l1 l2 l1' l2' a1 a2 a1' a2' = g1 * g2 * Δ1)
    (hD2 : tildeDelta2 δ δ' l1 l2 l1' l2' a1 a2 a1' a2' = g1 * Δ2)
    (h1 : (d0 * δ) ∣ (z * l1 - g2 * l2))
    (h2 : (d0 * δ') ∣ (z * l1' - g2 * l2')) :
    (d0 * δ * δ') ∣ (z * Δ1 - Δ2) := by
  have hdiv := compatibilidade_automatica_z_delta d0 δ δ' g2 z l1 l2 l1' l2' a1 a2 a1' a2' h1 h2
  rw [hD1, hD2] at hdiv
  have hmul : z * (g1 * g2 * Δ1) - g2 * (g1 * Δ2) = (g1 * g2) * (z * Δ1 - Δ2) := by ring
  rw [hmul] at hdiv
  exact hcop.symm.dvd_of_dvd_mul_left hdiv

lemma eq_zero_of_dvd_of_abs_lt {m x : ℤ} (hdvd : m ∣ x) (hlt : |x| < m) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd hdvd hlt

theorem injetividade_estrato_I
    (A δ δ' l1 l2 l1' l2' a1 a2 a1' a2' b1 b2 b1' b2' : ℤ)
    (hA_l1 : A < l1) (hA_l2 : A < l2) (hA_l1' : A < l1') (hA_l2' : A < l2')
    (hc_12 : IsCoprime l1 l2) (hc_11' : IsCoprime l1 l1') (hc_12' : IsCoprime l1 l2')
    (hc_21' : IsCoprime l2 l1') (hc_22' : IsCoprime l2 l2') (hc_1'2' : IsCoprime l1' l2')
    (hδ_1 : IsCoprime l1 δ) (hδ_2 : IsCoprime l2 δ)
    (hδ'_1' : IsCoprime l1' δ') (hδ'_2' : IsCoprime l2' δ')
    (ha1 : A < a1 ∧ a1 ≤ 2 * A) (ha2 : A < a2 ∧ a2 ≤ 2 * A)
    (ha1' : A < a1' ∧ a1' ≤ 2 * A) (ha2' : A < a2' ∧ a2' ≤ 2 * A)
    (hb1 : A < b1 ∧ b1 ≤ 2 * A) (hb2 : A < b2 ∧ b2 ≤ 2 * A)
    (hb1' : A < b1' ∧ b1' ≤ 2 * A) (hb2' : A < b2' ∧ b2' ≤ 2 * A)
    (heq : tildeDelta1 δ δ' l1 l2 l1' l2' a1 a2 a1' a2' =
           tildeDelta1 δ δ' l1 l2 l1' l2' b1 b2 b1' b2') :
    a1 = b1 ∧ a2 = b2 ∧ a1' = b1' ∧ a2' = b2' := by
  have hbal :
      δ * l1' * l2' * ((a1 - b1) * l1 - (a2 - b2) * l2) =
      δ' * l1 * l2 * ((a1' - b1') * l1' - (a2' - b2') * l2') := by
    unfold tildeDelta1 at heq
    linarith
  have hdvd_l1_prod : l1 ∣ (δ * l1' * l2' * l2) * (b2 - a2) := by
    refine ⟨δ * l1' * l2' * (b1 - a1) + δ' * l2 * ((a1' - b1') * l1' - (a2' - b2') * l2'), ?_⟩
    linear_combination hbal
  have hcop_l1 : IsCoprime l1 (δ * l1' * l2' * l2) :=
    ((hδ_1.mul_right hc_11').mul_right hc_12').mul_right hc_12
  have ha2_eq : a2 = b2 := by
    have hz := eq_zero_of_dvd_of_abs_lt (hcop_l1.dvd_of_dvd_mul_left hdvd_l1_prod) (by rw [abs_lt]; omega)
    omega
  have hdvd_l2_prod : l2 ∣ (δ * l1' * l2' * l1) * (a1 - b1) := by
    refine ⟨δ' * l1 * ((a1' - b1') * l1' - (a2' - b2') * l2'), ?_⟩
    subst ha2_eq
    linear_combination hbal
  have hcop_l2 : IsCoprime l2 (δ * l1' * l2' * l1) :=
    ((hδ_2.mul_right hc_21').mul_right hc_22').mul_right hc_12.symm
  have ha1_eq : a1 = b1 := by
    have hz := eq_zero_of_dvd_of_abs_lt (hcop_l2.dvd_of_dvd_mul_left hdvd_l2_prod) (by rw [abs_lt]; omega)
    omega
  have hdvd_l1'_prod : l1' ∣ (δ' * l1 * l2 * l2') * (b2' - a2') := by
    refine ⟨δ' * l1 * l2 * (b1' - a1'), ?_⟩
    subst ha1_eq ha2_eq
    linear_combination -hbal
  have hcop_l1' : IsCoprime l1' (δ' * l1 * l2 * l2') :=
    ((hδ'_1'.mul_right hc_11'.symm).mul_right hc_21'.symm).mul_right hc_1'2'
  have ha2'_eq : a2' = b2' := by
    have hz := eq_zero_of_dvd_of_abs_lt (hcop_l1'.dvd_of_dvd_mul_left hdvd_l1'_prod) (by rw [abs_lt]; omega)
    omega
  have hdvd_l2'_prod : l2' ∣ (δ' * l1 * l2 * l1') * (a1' - b1') := by
    refine ⟨0, ?_⟩
    subst ha1_eq ha2_eq ha2'_eq
    linear_combination -hbal
  have hcop_l2' : IsCoprime l2' (δ' * l1 * l2 * l1') :=
    ((hδ'_2'.mul_right hc_12'.symm).mul_right hc_22'.symm).mul_right hc_1'2'.symm
  have ha1'_eq : a1' = b1' := by
    have hz := eq_zero_of_dvd_of_abs_lt (hcop_l2'.dvd_of_dvd_mul_left hdvd_l2'_prod) (by rw [abs_lt]; omega)
    omega
  exact ⟨ha1_eq, ha2_eq, ha1'_eq, ha2'_eq⟩

/-- **Theorem 1.1 LP dominance (unweighted `w ≡ 1`, pure `ℓ²` in `α, β`, Region A: `g₁ ≤ g₂`)** -/
theorem dominancia_bloco_puro_L2_regiaoA
    (g0 g1 g2 d d0 u θ : ℚ)
    (_hg0 : 0 ≤ g0) (_hg1 : 0 ≤ g1) (_hg2 : 0 ≤ g2) (hd0 : 0 ≤ d0)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 7 / 64)
    (hcap : g0 + g1 + d ≤ u) (hreg : g1 ≤ g2) :
    (2 - 4 * θ) * g0 + (2 - 3 * θ) * g1 - θ * g2 + (2 - 4 * θ) * d + (2 * θ - 1) * d0
      ≤ (2 - 4 * θ) * u := by
  nlinarith

/-- **Theorem 1.1 LP dominance (unweighted `w ≡ 1`, pure `ℓ²` in `α, β`, Region B: `g₂ ≤ g₁`)** -/
theorem dominancia_bloco_puro_L2_regiaoB
    (g0 g1 g2 d d0 u θ : ℚ)
    (_hg0 : 0 ≤ g0) (_hg1 : 0 ≤ g1) (_hg2 : 0 ≤ g2) (hd0 : 0 ≤ d0)
    (_hθ0 : 0 ≤ θ) (hθ : θ ≤ 7 / 64)
    (hcap : g0 + g1 + d ≤ u) (hreg : g2 ≤ g1) :
    (2 - 4 * θ) * g0 + (3 / 2 - 3 * θ) * g1 + (1 / 2 - θ) * g2 + (2 - 4 * θ) * d + (2 * θ - 1) * d0
      ≤ (2 - 4 * θ) * u := by
  nlinarith

/-- **Theorem 1.2 LP dominance (bounded `β`, pure `ℓ²` in `α, ν`, no `g₂` saving needed)** -/
theorem dominancia_bloco_beta_inf
    (g0 g1 g2 d d0 u θ : ℚ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hd0 : 0 ≤ d0)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 7 / 64)
    (hcap : g0 + g1 + d ≤ u) :
    (1 - 4 * θ) * g0 + (1 / 2 - 3 * θ) * g1 - (1 / 2 + θ) * g2 + (2 - 4 * θ) * d + (2 * θ - 1) * d0
      ≤ (2 - 4 * θ) * u := by
  nlinarith

/-- **Theorem 1.1 Stratum II LP dominance (Bound 1 alone, no `g₂`-saving needed)** -/
theorem dominancia_estrato_II_B1
    (g0 g1 g2 d d0 u θ : ℚ)
    (_hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (_hg2 : 0 ≤ g2) (hd : 0 ≤ d) (hd0 : 0 ≤ d0)
    (_hθ0 : 0 ≤ θ) (hθ : θ ≤ 7 / 64)
    (hcap : g0 + g1 + d ≤ u) (hg2cap : g2 ≤ u) :
    (15 / 2 - 3 * θ) * u + (2 - 4 * θ) * g0 + (3 / 2 - 3 * θ) * g1 + (1 / 2 - θ) * g2 +
      (3 / 2 - 4 * θ) * d + (2 * θ - 1 / 2) * d0
      ≤ (10 - 8 * θ) * u := by
  nlinarith

/-- **Theorem 1.1 Stratum III LP dominance (Bound 1 alone, no `g₂`-saving needed)** -/
theorem dominancia_estrato_III_B1
    (g0 g1 g2 d d0 u θ : ℚ)
    (_hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (_hg2 : 0 ≤ g2) (hd0 : 0 ≤ d0) (hu : 0 ≤ u)
    (_hθ0 : 0 ≤ θ) (hθ : θ ≤ 7 / 64)
    (hcap : g0 + g1 + d ≤ u) (hg2cap : g2 ≤ u) :
    (7 - 2 * θ) * u + (2 - 4 * θ) * g0 + (3 / 2 - 3 * θ) * g1 + (1 / 2 - θ) * g2 +
      (2 - 4 * θ) * d + (2 * θ - 1) * d0
      ≤ (10 - 8 * θ) * u := by
  nlinarith

/-- **Theorem 1.3 LP dominance (small-`A` Weil bound at elementary Selberg `θ = 1/4`)** -/
theorem dominancia_bloco_weil_selberg
    (g0 g1 g2 d d0 u : ℚ)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (_hd0 : 0 ≤ d0)
    (hcap : g0 + g1 + d ≤ u) :
    (-1 / 2 : ℚ) * g0 + (-1 / 4 : ℚ) * g1 + (-3 / 4 : ℚ) * g2 + (1 / 2 : ℚ) * d + 0 * d0
      ≤ (1 / 2 : ℚ) * u := by
  linarith

/-- **Exact rational certification of all main exponents** -/
theorem expoentes_principais_certificados :
    -- Theorem 1.1 / 1.2 (θ = 7/64)
    (1 - 2 * (7 / 64 : ℚ)) / (6 - 8 * (7 / 64 : ℚ)) = 25 / 164 ∧
    (25 / 164 : ℚ) / 2 = 25 / 328 ∧
    -- Theorem 1.3 (Selberg-free small-A at L = N^(1/6))
    ((14 / 6 : ℚ) - 2) / 8 = 1 / 24 ∧
    -- Theorem 1.4 / Corollary 1.5 (twisted second moment of ζ(1/2 + it))
    (1 / 2 : ℚ) / (1 - (25 / 328 : ℚ)) = 164 / 303 ∧
    (164 / 303 : ℚ) > 207 / 389 ∧
    (164 / 303 : ℚ) > 8 / 15 ∧
    (1 / 2 : ℚ) / (1 - (1 / 12 : ℚ)) = 6 / 11 ∧
    -- Theorem 1.6 (convolutions in APs, pure l^2) + Fouvry transitions at N = X^(1/47)
    ((3 / 2 : ℚ) - 2 * (7 / 64 : ℚ)) / (2 * ((3 / 2 : ℚ) - 2 * (7 / 64 : ℚ)) + ((7 / 64 : ℚ) / 2 - 1 / 4)) = 164 / 303 ∧
    ((3 - 4 * (7 / 64 : ℚ)) + ((3 / 2 : ℚ) - 2 * (7 / 64 : ℚ)) + ((7 / 64 : ℚ) / 2 - 1 / 4)) /
      (2 * ((3 / 2 : ℚ) - 2 * (7 / 64 : ℚ)) + ((7 / 64 : ℚ) / 2 - 1 / 4)) = 467 / 303 ∧
    (207 / 389 - 164 / 303 : ℚ) / (-467 / 303 + 468 / 389 : ℚ) = 1075 / 39859 ∧
    (164 / 303 : ℚ) - (467 / 303 : ℚ) * (1 / 47 : ℚ) < (1 / 2 : ℚ) + (1 / 2 : ℚ) * (1 / 47 : ℚ) ∧
    (164 / 303 : ℚ) - (467 / 303 : ℚ) * (1 / 47 : ℚ) < (4 / 7 : ℚ) - (6 / 7 : ℚ) * (1 / 47 : ℚ) ∧
    -- Theorem 1.7 (nearly balanced convolutions N > X^{1/2}): θ = 7/64 and Selberg θ = 0
    (17 / 4 : ℚ) - (11 / 2 : ℚ) * (7 / 64 : ℚ) = 467 / 128 ∧
    (3 / 2 : ℚ) - 2 * (7 / 64 : ℚ) = 164 / 128 ∧
    (164 + 164 * (1 / 2 : ℚ)) / 467 = 246 / 467 ∧
    (246 / 467 : ℚ) = 1 / 2 + 25 / 934 ∧
    (6 + 6 * (1 / 2 : ℚ)) / 17 = 9 / 17 ∧
    -- Theorem 1.6 L <= N_sum^{1/4} margin
    (7 / 4 : ℚ) * (164 / 303 : ℚ) - 1 = -16 / 303 := by
  norm_num

/-- **Theorem 1.7 secondary inequalities** (`L <= N'^{1/4}`, `|vartheta| H <= M' N'`, Terms 2, 3, 5)
    follow automatically over `ℚ` from `1/2 ≤ λ < ρ`, `α ≥ 0`, `467 ρ - 164 λ < 164`, and
    `16 α + 451 ρ - 148 λ < 164`. -/
theorem teorema_1_7_desigualdades_secundarias
    (lam rho alp : ℚ)
    (hlam_lo : 1 / 2 ≤ lam) (hlam_lt : lam < rho) (_halp : 0 ≤ alp)
    (h1 : 467 * rho - 164 * lam < 164)
    (h2 : 16 * alp + 451 * rho - 148 * lam < 164) :
    rho < 164 / 303 ∧
    alp < 25 / 32 ∧
    (11 / 4 : ℚ) * rho - lam - 1 < -24 / 467 ∧
    alp - 1 < -7 / 32 ∧
    rho + (1 / 4 : ℚ) * lam - 3 / 4 < -89 / 1212 ∧
    (1 / 2 : ℚ) * alp + 2 * rho - 3 / 2 < -7 / 64 ∧
    (3 / 2 : ℚ) * rho - (1 / 4 : ℚ) * lam - 3 / 4 < -89 / 1212 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Theorem 1.7 strict dominance** over `FR18` (`56ρ - 23λ < 17`), `Wr26 Thm 2.2`
    (`34ρ - λ < 17`), `Wr26 §4` (`28ρ + 5λ < 17`), and `DRZ26 Thm 1.5` (`35ρ - 8λ < 14`)
    at EVERY point `1/2 ≤ λ < ρ`. -/
theorem teorema_1_7_dominancia_estrita
    (lam rho : ℚ)
    (hlam_lo : 1 / 2 ≤ lam) (hlam_lt : lam < rho) :
    (56 * rho - 23 * lam < 17 → 467 * rho - 164 * lam < 164) ∧
    (34 * rho - lam < 17 → 467 * rho - 164 * lam < 164) ∧
    (28 * rho + 5 * lam < 17 → 467 * rho - 164 * lam < 164) ∧
    (35 * rho - 8 * lam < 14 → 467 * rho - 164 * lam < 164) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

#print axioms compatibilidade_automatica_z_delta
#print axioms compatibilidade_dividida_g1_g2
#print axioms injetividade_estrato_I
#print axioms dominancia_bloco_puro_L2_regiaoA
#print axioms dominancia_bloco_puro_L2_regiaoB
#print axioms dominancia_bloco_beta_inf
#print axioms dominancia_estrato_II_B1
#print axioms dominancia_estrato_III_B1
#print axioms dominancia_bloco_weil_selberg
#print axioms expoentes_principais_certificados
#print axioms teorema_1_7_desigualdades_secundarias
#print axioms teorema_1_7_dominancia_estrita

end DoubleLargeSieveKloosterman
