module

public import Mathlib
public import Lemmas.Rectangles
public import Lemmas.Squares
public import Lemmas.TwoQubit
public import Lemmas.Comparison

@[expose] public section

open Matrix ComplexOrder
open scoped MatrixOrder

noncomputable section

namespace PPTDistanceDichotomy

variable {ι I J : Type}
  [Fintype ι] [DecidableEq ι]
  [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

abbrev M (i : Type) := Matrix i i ℂ

/-- Partial transposition on the second subsystem of `I × J`. -/
def partialTranspose (A : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun (i, j) (k, l) => A (i, l) (k, j)

/-- Trace norm `‖X‖₁ = Re Tr √(Xᴴ X)`. -/
def traceNorm (X : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Xᴴ * X)).trace.re

/-- A bipartite quantum state (positive semidefinite matrix of trace 1). -/
def state (R : M ι) : Prop := R.PosSemidef ∧ R.trace = 1

/-- A positive partial transpose (PPT) state on `I × J`. -/
def ppt (S : M (I × J)) : Prop := state S ∧ (partialTranspose S).PosSemidef

/-- Ordinary negativity `N(ρ) = (‖ρ^Γ‖₁ - 1) / 2`. -/
def neg (R : M (I × J)) : ℝ := (traceNorm (partialTranspose R) - 1) / 2

/-- Half partial-transpose trace distance between `R` and `S`. -/
def dist (R S : M (I × J)) : ℝ := traceNorm (partialTranspose R - partialTranspose S) / 2

/-- Optimal partial-transpose trace distance `D_PT(ρ)` to the PPT states. -/
def opt (R : M (I × J)) : ℝ := sInf {d | ∃ S, ppt S ∧ d = dist R S}

/-- Sharp dimensional comparison constant `c(m, n) = sup_{N(ρ) > 0} D_PT(ρ) / N(ρ)`. -/
def sharpConstant (m n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ R : M (Fin m × Fin n), state R ∧ 0 < neg R ∧ r = opt R / neg R}

/-- Quadratic square-dimension parameter `t_m = (√(m² + 2m - 1) - (m - 1)) / 2`. -/
def squareT (m : ℕ) : ℝ :=
  (Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ) - 1) - ((m : ℝ) - 1)) / 2

/-- Sharp square-dimension quadratic upper bound `b_m = m - 1 + t_m² < m`. -/
def squareBound (m : ℕ) : ℝ :=
  ((m : ℝ) - 1) + (squareT m) ^ 2

/-- Explicit `2 × 3` rank-2 witness state `ρ_* = (P(e₀₀ + 4 e₀₂ + e₁₁) + 256 P(e₁₂)) / 274`
parametrized at `z = 1 / 4`. -/
def witnessVec (a b c d e f : ℂ) : Fin 2 × Fin 3 → ℂ :=
  fun i => ![![a, b, c], ![d, e, f]] i.1 i.2

def witnessOut (x : Fin 2 × Fin 3 → ℂ) : M (Fin 2 × Fin 3) :=
  Matrix.of fun i j => x i * star (x j)

def witnessRho (z : ℝ) : M (Fin 2 × Fin 3) :=
  (1 + z ^ 2 + 2 * z ^ 4)⁻¹ •
    (witnessOut (witnessVec (z ^ 2) 0 z 0 (z ^ 2) 0) + witnessOut (Pi.single (1, 2) 1))

theorem universal_upper_refined {R : M (I × J)} (hr : state R) :
    let d : ℝ := min (Fintype.card I : ℝ) (Fintype.card J : ℝ)
    opt R ≤ d * neg R * (1 + neg R) / (1 + d * neg R) :=
  GanardiSharp.universalUpper_refined hr

theorem exact_sharp_constant_rect {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : m ≠ n) :
    sharpConstant m n = min (m : ℝ) (n : ℝ) ∧
    (∀ R : M (Fin m × Fin n), state R → 0 < neg R → opt R / neg R < min (m : ℝ) (n : ℝ)) :=
  GanardiSharp.exact_sharp_constant_rect hm hn hne

theorem square_constant_bounds {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) - 1 ≤ sharpConstant m m ∧ sharpConstant m m ≤ (m : ℝ) ∧
    (∀ R : M (Fin m × Fin m), state R → 0 < neg R → opt R / neg R < (m : ℝ)) :=
  GanardiSharp.square_constant_bounds hm

theorem square_sharp_separation {m : ℕ} (hm : 2 ≤ m) :
    sharpConstant m m ≤ squareBound m ∧ squareBound m < (m : ℝ) :=
  GanardiSquare.square_sharpConstant_sharp_separation hm

theorem ppt_floor_hard_barrier {m : ℕ} (hm : 2 ≤ m) {Q : M (Fin m × Fin m)} {α : ℝ}
    (hQ_pt : (partialTranspose Q).PosSemidef)
    (hQ_phi : (Q - vecMulVec
      (fun p : Fin m × Fin m => if p.1 = p.2 then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0)
      (star (fun p : Fin m × Fin m => if p.1 = p.2 then (((Real.sqrt (m : ℝ))⁻¹ : ℝ) : ℂ) else 0))).PosSemidef)
    (hQ_floor : (Q - α • (1 : M (Fin m × Fin m))).PosSemidef) :
    (m : ℝ) - 1 / ((m : ℝ) + 1) ≤ Q.trace.re - α :=
  GanardiSquare.ppt_floor_hard_barrier hm hQ_pt hQ_phi hQ_floor

theorem sharp_two_qubit : sharpConstant 2 2 = 1 :=
  GanardiTwoQubit.sharp_two_qubit

theorem pure_opt_eq_neg {x : I × J → ℂ} (hR : state (vecMulVec x (star x))) :
    opt (vecMulVec x (star x)) = neg (vecMulVec x (star x)) :=
  GanardiSharp.pure_opt_eq_neg hR

theorem rank_two_counterexample_strict_comparison :
    state (witnessRho (1 / 4)) ∧ 0 < neg (witnessRho (1 / 4)) ∧
    48 - 8 * Real.sqrt 34 < 271 / 200 ∧
    (271 : ℝ) / 200 < opt (witnessRho (1 / 4)) / neg (witnessRho (1 / 4)) :=
  Gap.strictComparison

end PPTDistanceDichotomy
end
end
