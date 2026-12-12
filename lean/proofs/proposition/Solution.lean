-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.QuantumChannels.SwitchUselessConcatenationRefutation

section

open MitraBadhaniGhosh (QubitMatrix AncillaMatrix)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open D5.S3.Quantum.QuantumChannels.IptPptSquaredEquivalence (IsEB SEP)
open D5.S3.QuantumChannels.SwitchUselessConcatenationRefutation
  (IsKrausChannel switchPlus switchMinus CompletelyUseless composeKraus result)

private theorem krausMap_eq {ι : Type} [Fintype ι] (K : ι → QubitMatrix) :
    MitraBadhaniGhosh.krausMap K = MatrixMap.of_kraus K K := by
  apply LinearMap.ext
  intro X
  simp [MitraBadhaniGhosh.krausMap, MatrixMap.of_kraus, LinearMap.sum_apply]

set_option maxRecDepth 4096 in
private theorem amplify_eq (r : ℕ) (Φ : MatrixMap (Fin 2) (Fin 2) ℂ) :
    MitraBadhaniGhosh.amplify r Φ = MatrixMap.kron Φ (MatrixMap.id (Fin r) ℂ) := by
  first
  | rfl
  | simp [MitraBadhaniGhosh.amplify, MatrixMap.kron, MatrixMap.id]

private theorem separable_iff (r : ℕ) (P : AncillaMatrix r) :
    MitraBadhaniGhosh.IsSeparable r P ↔ P ∈ SEP ℂ 2 r := by
  constructor <;> rintro ⟨k, x, y, h⟩ <;> first
  | exact ⟨k, x, y, h⟩
  | exact ⟨k, x, y, h.symm⟩

private theorem entanglementBreaking_iff (Φ : MatrixMap (Fin 2) (Fin 2) ℂ) :
    MitraBadhaniGhosh.IsEntanglementBreaking Φ ↔ IsEB Φ := by
  constructor
  · intro h r P hP
    have hSep := (separable_iff r _).mp (h r P hP)
    rw [amplify_eq] at hSep
    exact hSep
  · intro h r P hP
    apply (separable_iff r _).mpr
    rw [amplify_eq]
    exact h r P hP

private theorem completelyUseless_iff {ι : Type} [Fintype ι] (K : ι → QubitMatrix) :
    MitraBadhaniGhosh.CompletelyUseless K ↔ CompletelyUseless K := by
  simp only [MitraBadhaniGhosh.CompletelyUseless, CompletelyUseless,
    MitraBadhaniGhosh.switchPlus, MitraBadhaniGhosh.switchMinus, switchPlus, switchMinus,
    krausMap_eq, entanglementBreaking_iff]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  apply result
  intro ι κ instι instκ K L hK hL hUselessK hUselessL
  have hKTarget : MitraBadhaniGhosh.IsKrausChannel K := hK
  have hLTarget : MitraBadhaniGhosh.IsKrausChannel L := hL
  have hComposed := hTarget ι κ K L hKTarget hLTarget
    ((completelyUseless_iff K).mpr hUselessK) ((completelyUseless_iff L).mpr hUselessL)
  have hCompose : MitraBadhaniGhosh.composeKraus L K = composeKraus L K := rfl
  rw [hCompose] at hComposed
  exact (completelyUseless_iff (composeKraus L K)).mp hComposed

end
