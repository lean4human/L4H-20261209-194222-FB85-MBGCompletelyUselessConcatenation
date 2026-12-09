import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

abbrev MitraBadhaniGhosh.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

abbrev MitraBadhaniGhosh.AncillaMatrix (r : ℕ) :=
  Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℂ

open MitraBadhaniGhosh

/-- Kraus completeness for a qubit channel. -/
def MitraBadhaniGhosh.IsKrausChannel {ι : Type} [Fintype ι]
    (K : ι → QubitMatrix) : Prop :=
  ∑ i, (K i)ᴴ * K i = 1

/-- The linear map associated with a finite family of Kraus operators. -/
noncomputable def MitraBadhaniGhosh.krausMap {ι : Type} [Fintype ι]
    (K : ι → QubitMatrix) : QubitMatrix →ₗ[ℂ] QubitMatrix :=
  ∑ i : ι, {
    toFun X := K i * X * (K i)ᴴ
    map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' c X := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  }

/-- The tensor product of a qubit map with the identity on the ancilla. -/
noncomputable def MitraBadhaniGhosh.amplify (r : ℕ)
    (Φ : QubitMatrix →ₗ[ℂ] QubitMatrix) :
    AncillaMatrix r →ₗ[ℂ] AncillaMatrix r :=
  let tensorBasis := Module.Basis.tensorProduct
    (Matrix.stdBasis ℂ (Fin 2) (Fin 2)) (Matrix.stdBasis ℂ (Fin r) (Fin r))
  let coefficients := LinearMap.toMatrix tensorBasis tensorBasis
    (TensorProduct.map Φ
      (LinearMap.id : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ))
  let reorder := Equiv.prodProdProdComm (Fin 2) (Fin 2) (Fin r) (Fin r)
  let productBasis := Matrix.stdBasis ℂ (Fin 2 × Fin r) (Fin 2 × Fin r)
  Matrix.toLin productBasis productBasis (Matrix.reindex reorder reorder coefficients)

/-- The separable positive cone on the output and ancilla. -/
def MitraBadhaniGhosh.IsSeparable (r : ℕ) (P : AncillaMatrix r) : Prop :=
  ∃ (k : ℕ) (x : Fin k → Fin 2 → ℂ) (y : Fin k → Fin r → ℂ),
    P = ∑ j, Matrix.kroneckerMap (· * ·)
      (Matrix.vecMulVec (x j) (star (x j)))
      (Matrix.vecMulVec (y j) (star (y j)))

/-- Entanglement breaking also applies to the subnormalized switch branches. -/
def MitraBadhaniGhosh.IsEntanglementBreaking
    (Φ : QubitMatrix →ₗ[ℂ] QubitMatrix) : Prop :=
  ∀ (r : ℕ) (P : AncillaMatrix r),
    P.PosSemidef → IsSeparable r (amplify r Φ P)

/-- The two completely positive maps from equation (8). -/
noncomputable def MitraBadhaniGhosh.switchPlus {ι : Type} [Fintype ι]
    (K : ι → QubitMatrix) : QubitMatrix →ₗ[ℂ] QubitMatrix :=
  krausMap (fun p : ι × ι => (1 / 2 : ℂ) • (K p.1 * K p.2 + K p.2 * K p.1))

noncomputable def MitraBadhaniGhosh.switchMinus {ι : Type} [Fintype ι]
    (K : ι → QubitMatrix) : QubitMatrix →ₗ[ℂ] QubitMatrix :=
  krausMap (fun p : ι × ι => (1 / 2 : ℂ) • (K p.1 * K p.2 - K p.2 * K p.1))

def MitraBadhaniGhosh.CompletelyUseless {ι : Type} [Fintype ι]
    (K : ι → QubitMatrix) : Prop :=
  IsEntanglementBreaking (krausMap K) ∧
    IsEntanglementBreaking (switchPlus K) ∧ IsEntanglementBreaking (switchMinus K)

/-- The first channel acts by K and the second acts by L. -/
def MitraBadhaniGhosh.composeKraus {ι κ : Type}
    (L : κ → QubitMatrix) (K : ι → QubitMatrix) : ι × κ → QubitMatrix :=
  fun p => L p.2 * K p.1

/-- Mitra, Badhani and Ghosh, Conjecture 1 for qubit channels. -/
def wishpool_target_prop : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
    (K : ι → MitraBadhaniGhosh.QubitMatrix) (L : κ → MitraBadhaniGhosh.QubitMatrix),
    MitraBadhaniGhosh.IsKrausChannel K → MitraBadhaniGhosh.IsKrausChannel L →
    MitraBadhaniGhosh.CompletelyUseless K → MitraBadhaniGhosh.CompletelyUseless L →
    MitraBadhaniGhosh.CompletelyUseless (MitraBadhaniGhosh.composeKraus L K)
