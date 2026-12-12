# Auditoria de R24308 e R24309 em 12/12/2026

Lean 4.33.1 e Mathlib v4.33.1. A compilação da cadeia de 175 módulos usou a redução R4 do projeto e o módulo Join da R24307. Com as dependências no LEAN_PATH, compile Cover, Seats e SparseJoin nessa ordem. Frontier depende diretamente de Weighted da R24306. Cada arquivo contém as consultas #print axioms.

Em Seats, a prova da cota para a diferença de cardinalidades agora usa explicitamente a desigualdade para os vértices ruins. A positividade da potência usa Nat.pow_pos. Em Frontier, common dispensa DecidableEq V. Nenhuma hipótese matemática foi adicionada.

**Alcance.** sparse_join conclui Embeds D G sob a indução menor, BothPlan, Budget, separação das laterais e os demais requisitos de capacidade e orientação do enunciado. A dedução de Budget pela cota linear continua escrita. Frontier prova os lemas de contagem e aritmética. A construção completa para o centroide de grau dois continua escrita. A Frente 1 permanece aberta.

## Arquivos e resultados

### [Cover.lean](../R24308/Cover.lean)

SHA-256 `6636c803b5cfc0fda349d5dec78daf4bc153f0da482ca2cb4245a4289a8b1c8c`

```text
'SumnerLowDegree.Sparse.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Sparse.outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Sparse.inner' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [Seats.lean](../R24308/Seats.lean)

SHA-256 `0aba934711b44399994f0162731286e7837c65bbe5ba9e51325448609ac12aea`

```text
'SumnerLowDegree.Sparse.supports' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Sparse.few' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Sparse.seats' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [SparseJoin.lean](../R24308/SparseJoin.lean)

SHA-256 `f8ec34ce06d8515783ec5efd6511ca8108afd6142593ae1a07db60078eef94b4`

```text
'SumnerLowDegree.Bridge.sparse_join' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [Frontier.lean](../R24309/Frontier.lean)

SHA-256 `3ea0eeaabeda450d32b43c3c906d254df9cab0f68b1a1dd96b3c2d85f1bb6bef`

```text
'SumnerLowDegree.Frontier.lowIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Frontier.incidences' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Frontier.chooseCenter' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Frontier.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumnerLowDegree.Frontier.five' depends on axioms: [propext, Quot.sound]
'SumnerLowDegree.Frontier.candidates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

