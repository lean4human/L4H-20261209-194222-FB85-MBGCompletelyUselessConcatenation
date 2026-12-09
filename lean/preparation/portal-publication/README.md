# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mitra–Badhani–Ghosh Conjecture 1 on concatenating completely useless qubit channels

## Original statement

    Is the concatenation $\Phi_L\circ\Phi_K$ of any two completely useless qubit channels $\Phi_K$ and $\Phi_L$ again completely useless for entanglement transfer? The switch is applied after concatenation, to two copies of $\Phi_L\circ\Phi_K$, whose Kraus family is $(L_jK_i)_{(i,j)\in A\times B}$.

## Source or original work

    Arindam Mitra, Himanshu Badhani and Sibasish Ghosh, “Improvement in quantum communication using quantum switch,” arXiv:2108.14001v6 (10 April 2023), Physica Scripta 98, 045101 (2023), DOI 10.1088/1402-4896/acbcf7. Section III.B, PDF and printed p. 8, Conjecture 1 and the definition of complete uselessness immediately above it. Figure 4 on p. 7 gives the concatenation before the switch.

## Definitions and assumptions

    Let $K=(K_i)_{i\in A}$ and $L=(L_j)_{j\in B}$ be finite families of $2\times 2$ complex matrices with $\sum_{i\in A}K_i^\dagger K_i=I$ and $\sum_{j\in B}L_j^\dagger L_j=I$. Write $\Phi_K(X)=\sum_{i\in A}K_i X K_i^\dagger$, and similarly for $\Phi_L$. The switch uses two copies of the given channel. Its branches $C_\pm(\Phi_K)$ are the completely positive maps with Kraus operators $(K_iK_{i'}\pm K_{i'}K_i)/2$ indexed by $(i,i')\in A\times A$. A completely positive map is entanglement breaking if its tensor product with the identity on every finite-dimensional ancilla sends every positive semidefinite matrix to the separable positive cone. This criterion applies to the switch branches with their original subnormalization. A channel $\Phi$ is completely useless for entanglement transfer when $\Phi$, $C_+(\Phi)$ and $C_-(\Phi)$ are all entanglement breaking.
