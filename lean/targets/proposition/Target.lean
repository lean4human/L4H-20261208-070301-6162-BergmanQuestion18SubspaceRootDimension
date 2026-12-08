import Mathlib

/-- `powSucc x k` is the product of `k + 1` copies of `x`. -/
def BergmanQuestion18.powSucc {A : Type*} [Mul A] (x : A) : ℕ → A
  | 0 => x
  | k + 1 => BergmanQuestion18.powSucc x k * x

/-- The subspace spanned by all products of `k + 1` elements of `R`. -/
def BergmanQuestion18.algebraPower {F R : Type*} [Field F] [NonUnitalCommRing R]
    [Module F R] [SMulCommClass F R R] [IsScalarTower F R R] : ℕ → Submodule F R
  | 0 => ⊤
  | k + 1 => Submodule.map₂ (LinearMap.mul F R) (BergmanQuestion18.algebraPower k) ⊤

/-- Bergman's Question 18 in *Thoughts on Eggert's Conjecture*, §4. -/
def wishpool_target_prop : Prop :=
  ∀ (F R : Type*) [Field F] [IsAlgClosed F]
    [NonUnitalCommRing R] [Module F R] [SMulCommClass F R R] [IsScalarTower F R R]
    [FiniteDimensional F R],
    (∃ k : ℕ, BergmanQuestion18.algebraPower (F := F) (R := R) k = ⊥) →
    ∀ (U : Submodule F R) (m n : ℕ), 1 ≤ m → m ≤ n →
      (∀ u ∈ U, u ≠ 0 → ∃ r : R,
        BergmanQuestion18.powSucc r (m - 1) = u ∧
        BergmanQuestion18.powSucc r (n - 1) ≠ 0) →
      n * Module.finrank F U ≤ Module.finrank F R
