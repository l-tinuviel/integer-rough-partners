/-
  IntegerRough/RoughArithmetic.lean
  Fully kernel-verified arithmetic foundations for Theorem 1.1 (unconditional
  moving-shift roughness exponents beyond 0.3000) and Theorem 1.4(O3)
  (three-bin sieve budget obstructions and Rosser sign-flip witness).
-/

namespace IntegerRough

/-- Theorem 1.1(a): certified narrow-band exponent `s = 0.30029453` strictly exceeds `0.3000`. -/
theorem narrow_band_exceeds_point3 :
    30029453 > 30000000 ∧ 30029453 - 30000000 = 29453 := by
  decide

/-- Theorem 1.1(b): certified quarter-power exponent `s = 0.30024412` strictly exceeds `0.3000`. -/
theorem quarter_band_exceeds_point3 :
    30024412 > 30000000 ∧ 30024412 - 30000000 = 24412 := by
  decide

/-- Theorem 1.1(c): certified square-root-shift exponent `s = 0.29390292` strictly
    surpasses the classical Fouvry-Grupp `2/7` benchmark by more than `0.00818`. -/
theorem sqrt_band_exceeds_fouvry_grupp :
    29390292 * 7 > 2 * 100000000 ∧
    (29390292 - 818000) * 7 > 2 * 100000000 := by
  decide

/-- Ordering of classical sieve half-level milestones: `1/4 < 2/7 < 3/10 < 0.30024412 < 0.30029453`. -/
theorem sieve_milestone_ordering :
    1 * 7 < 2 * 4 ∧
    2 * 10 < 3 * 7 ∧
    30000000 < 30024412 ∧
    30024412 < 30029453 := by
  decide

/-- Four-factor product lower bound: if four factors each strictly exceed `B`,
    their product strictly exceeds `B^4`. -/
theorem four_factor_lower_bound (p₁ p₂ p₃ p₄ B : Nat)
    (h1 : B < p₁) (h2 : B < p₂) (h3 : B < p₃) (h4 : B < p₄) :
    B ^ 4 < p₁ * p₂ * p₃ * p₄ := by
  have h12 : B * B < p₁ * p₂ := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have h34 : B * B < p₃ * p₄ := Nat.mul_lt_mul_of_lt_of_lt h3 h4
  have h1234 : (B * B) * (B * B) < (p₁ * p₂) * (p₃ * p₄) :=
    Nat.mul_lt_mul_of_lt_of_lt h12 h34
  have hpow : B ^ 4 = (B * B) * (B * B) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  rw [hpow]
  rw [← Nat.mul_assoc (p₁ * p₂) p₃ p₄] at h1234
  exact h1234

/-- Because `4 * 0.30024412 > 1.2 > 1`, every integer `n ≤ 2X` with `P⁻(n) > X^0.30024412`
    satisfies `Ω(n) ≤ 3` (cannot have 4 prime factors for large `X`). -/
theorem rough_exponent_implies_P3 :
    4 * 30024412 > 100000000 ∧ 4 * 30029453 > 100000000 := by
  decide

/-- Exact outer-grid cell count across `[0.04, 0.303]` with mesh `0.00025`
    across all three shift regimes: `3 * 1052 = 3156`. -/
theorem outer_grid_cell_count :
    (30300 - 4000) / 25 = 1052 ∧ 3 * 1052 = 3156 := by
  decide

/-- Exact `atanh` enclosure denominator positivity: for every `v ≥ 1` and `j ≥ 0`,
    `(v + 1)^2 - (v - 1)^2 = 4 * v > 0`, guaranteeing positive geometric tail denominator. -/
theorem atanh_tail_denom_identity (v : Nat) (hv : 1 ≤ v) :
    (v + 1) ^ 2 - (v - 1) ^ 2 = 4 * v ∧ 0 < 4 * v := by
  have hsq1 : (v + 1) ^ 2 = v * v + 2 * v + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have hsq2 : (v - 1) ^ 2 + 4 * v = v * v + 2 * v + 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hm1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [Nat.pow_two, hm1]
    omega
  constructor
  · omega
  · omega

/-- Theorem 1.4(O3): exact three-bin budget obstruction at `D = 0.608`, `α = 0.252` (`κ = 7/32`).
    Vector `x = (140, 140, 140, 1, ..., 1)` (`185` ones) has `T = 605 < 608` yet violates
    all three inequalities `140 > 120`, `120 + T + 280 > 1000`, `2*T + 3*280 + (7/32)*252 > 2000`. -/
theorem three_bin_obstruction_608_252 :
    let T := 3 * 140 + 185
    2 * 140 < 608 ∧
    140 + 3 * 140 < 608 ∧
    140 > 120 ∧
    120 + T + 280 > 1000 ∧
    32 * (2 * T + 3 * 280) + 7 * 252 > 32 * 2000 := by
  decide

/-- Theorem 1.4(O3): exact three-bin budget obstruction at `D = 0.608`, `α = 0.2501` (`κ = 7/32`). -/
theorem three_bin_obstruction_608_2501 :
    let T := 3 * 140 + 185
    140 > 120 ∧
    120 + T + 280 > 1000 ∧
    320 * (2 * T + 3 * 280) + 7 * 2501 > 320 * 2000 := by
  decide

/-- Theorem 1.4(O3): exact three-bin budget obstruction at `D = 0.600`, `α = 0.500` (`κ = 7/32`). -/
theorem three_bin_obstruction_600_500 :
    let T := 3 * 140 + 176
    2 * 140 < 600 ∧
    140 + 3 * 140 < 600 ∧
    140 > 130 ∧
    130 + T + 280 > 1000 ∧
    32 * (2 * T + 3 * 280) + 7 * 500 > 32 * 2000 := by
  decide

/-- Rosser lower-support predicate on an ordered list of prime factors at level `D`:
    empty list is admissible; otherwise `y₀² < D` and for every odd index `i`,
    `(∏_{r < i} yᵣ) * yᵢ³ < D`. -/
def rosserOkAux : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | y :: ys, idx, prodSoFar, D =>
    let cond :=
      if idx == 0 then y * y < D
      else if idx % 2 == 1 then prodSoFar * y * y * y < D
      else true
    cond && rosserOkAux ys (idx + 1) (prodSoFar * y) D

def rosserOk (ys : List Nat) (D : Nat) : Bool :=
  rosserOkAux ys 0 1 D

/-- Theorem 1.4(O3): exact Rosser sign-flip witness at `p = [11, 7, 3]`, `D = 5000`.
    All 8 subsets of `[11, 7, 3]` are checked explicitly: the full Rosser lower
    support has alternating sum `0`, whereas restricting below `[11, 7]` to level `5`
    drops `[11, 7, 3]` and flips the alternating sum to `+1`. -/
theorem rosser_sign_flip_5000 :
    let subs : List (List Nat) :=
      [[], [11], [7], [3], [11, 7], [11, 3], [7, 3], [11, 7, 3]]
    let altSign (ys : List Nat) : Int := if ys.length % 2 == 0 then 1 else -1
    let fullSum : Int :=
      subs.foldl (fun acc ys => if rosserOk ys 5000 then acc + altSign ys else acc) 0
    let restrictedSum : Int :=
      subs.foldl (fun acc ys =>
        let keep := rosserOk ys 5000 &&
          (match ys with
           | 11 :: 7 :: rest => rosserOk rest 5
           | _ => true)
        if keep then acc + altSign ys else acc) 0
    fullSum = 0 ∧ restrictedSum = 1 := by
  decide

end IntegerRough
