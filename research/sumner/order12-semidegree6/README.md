# Sumner em ordem 12 e semigrau mínimo exato 6

A redução `R4.H2.R2.H1` permite seis ou sete folhas quando `n = 12`. O catálogo da R24202, sozinho, cobre 3.337 representantes de sete folhas. A auditoria estabelece que esses três mil casos são exatamente o complemento da triagem por pivô no censo de sete folhas. Nas seis folhas, sob Sumner para ordens menores, restam 265 representantes depois dos cortes e da exclusão de centroides mistos. [Enunciado de R4.H2.R2.H1](https://lefttosolve.com/api/problems/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R2.H1) · [R24202](https://github.com/rafajero/open-math-agents/commit/030cd613fca2a150ac8a807ff05e3777f30992d2).

## O obstáculo ao transporte pelo catálogo

Se (k) é o número de folhas, as hipóteses de `R4.H2.R2.H1` dão (16\le3k) e (5\le12-k), logo (6\le k\le7). Considere um caminho em seis vértices (v_0,\ldots,v_5) com uma folha própria em cada vértice. Oriente cada aresta da fonte para o sumidouro da bipartição. Essa árvore tem seis folhas e seis vértices internos. Em qualquer coração da redução, os vértices exteriores têm grau de entrada ou de saída igual a um. Na árvore antidirecionada isso obriga cada vértice exterior a ser folha. Assim, um coração teria de conter todos os seis vértices internos.

Isomorfismo e reversão global conservam o número de folhas. Um mergulho injetivo de uma árvore de 12 vértices em um representante do mesmo tamanho seria uma bijeção de vértices. As duas árvores têm 11 arcos, então os conjuntos de arcos coincidiriam sob essa bijeção. Logo, nem esse tipo de transporte pode levar a árvore de seis folhas ao catálogo de sete folhas.

`VerificacaoOrdem12.lean` formaliza a faixa de folhas, os graus da árvore explícita e a impossibilidade de um coração de quatro vértices. Além disso, verifica um torneio explícito de ordem 22 com um grau de saída 6, seis graus 10 e quinze graus 11. O torneio conserva os arcos de passo 1 e 2 na ordem cíclica, o que dá um ciclo dirigido mesmo após excluir um vértice. São verificações das restrições de folhas, coração, graus e conectividade. As duas exclusões de absorção do enunciado oficial exigem argumentos adicionais. A auditoria usa Lean 4.33.1, commit `819816b2`, e somente `propext`, `Classical.choice` e `Quot.sound` quando há axiomas.

## Sete folhas

O núcleo da árvore tem cinco vértices. Enumera-se o núcleo não orientado por numerações em que cada pai antecede os filhos. Cada núcleo admite todas as escolhas de orientação dos seus quatro arcos. Depois, as sete folhas são recuperadas por um multiconjunto de pares (pai, sentido), com pelo menos uma folha anexada a cada extremidade do núcleo. As simetrias do núcleo e a reversão permitem escolher representantes. A regeneração coincide linha a linha com os 37.232 representantes da R24164. O fonte disponível do transporte é `Sumner.Round64.catalogSeven`.

Ao retirar um vértice-pivô da árvore, separam-se as componentes que entram nele das que saem dele. Suponha que os dois conjuntos de componentes se imergem em torneios de ordens (a) e (b), respectivamente. Um vértice hospedeiro com grau de saída (d) serve de imagem do pivô se (a\le21-d) e (b\le d). As duas imersões ocupam vizinhanças disjuntas. Para cada representante, a auditoria reconstrói essas cotas a partir dos registros de florestas e compara os 12 pares com o censo.

Num torneio de ordem 22 e semigrau mínimo exato 6, os graus de saída pertencem a \([6,15]\), têm soma 231 e pelo menos um é 6 ou 15. Para cada prefixo próprio de (j) graus ordenados, a soma é pelo menos \(\binom{j}{2}+1\), pois a conectividade forte dá um arco que sai do conjunto. A desigualdade também limita a 12 o número de ocorrências de 6. No torneio reverso, ela dá a mesma cota para 15. Uma programação dinâmica testa se um espectro com essas propriedades pode evitar **todos** os graus que permitem um pivô. Os extremos de cada bloco de graus iguais bastam para verificar as desigualdades dentro do bloco, pois o excesso sobre \(\binom{j}{2}\) é côncavo nesse intervalo.

| Certificado | Representantes |
|---|---:|
| Todo espectro admissível tem um grau que permite o pivô | 33.895 |
| Existe espectro admissível para a triagem. Os arcos coincidem com os de uma entrada certificada por `Front202.complete` | 3.337 |
| Total | 37.232 |

Isso demonstra a cobertura do ramo de sete folhas por dois mecanismos combinados, com separação e transporte verificados por enumeração finita e imersões do catálogo já formalizadas. A composição integral no tipo oficial de `R4.H2.R2.H1` ainda carece de compilação em Lean.

## Seis folhas

A mesma enumeração, agora sobre um núcleo de seis vértices, gerou 73.387 representantes. Para testar a exclusão do coração, percorrem-se as subárvores conexas de quatro vértices. Cada componente externa tem uma única aresta de ligação ao coração. Como não pode haver aresta entre as duas classes exteriores, cada componente precisa ter só vértices com grau de entrada um ou só vértices com grau de saída um. Isso também basta para classificar as componentes externas nas duas classes exigidas pelo enunciado.

Para as árvores sem coração, além das cotas existentes aplicou-se Sumner em cada componente menor que 12 e empacotaram-se as imersões em conjuntos disjuntos. Uma componente unitária requer um vértice, e uma componente de ordem (t\ge2) requer (2t-2). As cotas de uma árvore pequena são aperfeiçoadas por recorrência nas duas florestas obtidas depois de retirar um pivô. Se a soma dos graus exclui um torneio sem pivô, o tamanho testado serve como cota. A última etapa usa as desigualdades fracas de prefixo em torneios arbitrários e a remoção de uma folha. Para restaurar a folha, um conjunto dominador, ou o dual, de tamanho no máximo \(\lfloor\log_2(h+1)\rfloor\) assegura a direção certa em um torneio de ordem (h). O conjunto é obtido escolhendo um pivô que domina pelo menos metade das posições restantes a cada passo.

| Motivo de eliminação ou situação | Representantes |
|---|---:|
| Coração de quatro vértices | 32.134 |
| Pivô e cotas anteriores | 37.996 |
| Pivô e empacotamento sob indução | 502 |
| Cotas recursivas e soma dos graus | 2.419 |
| Remoção de folha, reversão e prefixos fracos | 57 |
| Centroide misto, excluído por R24325 sob a indução | 14 |
| Centroide puro ainda sem certificado desta triagem | 265 |
| Total | 73.387 |

A triagem deixa um caso que admite a sequência (6,10^{\times6},11^{\times15}), conferida no torneio explícito em Lean. A sequência mostra onde o método de pivô e espectro perde força. Os 265 remanescentes são candidatos da triagem. Para fechar esse ramo, resta tratar a absorção ou construir as imersões para essas árvores. [Prova da pureza do centroide na R24325](https://github.com/rafajero/open-math-agents/blob/e27b40c3a5f412bb4b5dac4ef0338e48d0c2663e/research/sumner/centroid-descent/Sumner_R24325.lean).

## Reproduzir

```bash
python3 check_ordem12.py refs verificacao --six
lean VerificacaoOrdem12.lean
```

Os arquivos `sete.jsonl` e `seis.jsonl` mantêm uma linha por representante. O SHA-256 do censo da R24164 é `47148f75391a87ded055138460bd4b5c1c73976cac5e752673c456c4fdae641b`.

## Lemas verificados em Lean

```lean
import Lean

namespace SumnerOrderTwelve

theorem leafCases {k : Nat} (_hLeaf : 4 < k) (hRatio : 12 + 4 ≤ 3 * k)
    (hCore : 5 ≤ 12 - k) : k = 6 ∨ k = 7 := by
  omega

def comb : List (Nat × Nat) :=
  [(0,1), (2,1), (2,3), (4,3), (4,5), (0,6), (7,1), (2,8), (9,3), (4,10), (11,5)]

def indegree (edges : List (Nat × Nat)) (v : Nat) : Nat :=
  edges.countP fun e => e.2 == v

def outdegree (edges : List (Nat × Nat)) (v : Nat) : Nat :=
  edges.countP fun e => e.1 == v

def degree (edges : List (Nat × Nat)) (v : Nat) : Nat :=
  indegree edges v + outdegree edges v

def leaves (edges : List (Nat × Nat)) : List Nat :=
  (List.range 12).filter fun v => degree edges v == 1

theorem combDegrees : (List.range 12).map (degree comb) = [2,3,3,3,3,2,1,1,1,1,1,1] := by
  decide

theorem combLeaves : leaves comb = [6,7,8,9,10,11] := by
  decide

theorem combAntidirected : ∀ v : Fin 12,
    indegree comb v.val = 0 ∨ outdegree comb v.val = 0 := by
  decide

theorem exteriorIsLeaf {i o : Nat} (antidirected : i = 0 ∨ o = 0)
    (exterior : i = 1 ∨ o = 1) : i + o = 1 := by
  omega

theorem outsideCombHasDegreeOne (heart : List Nat)
    (h : ∀ v : Fin 12, v.val ∉ heart → indegree comb v.val = 1 ∨ outdegree comb v.val = 1)
    (v : Fin 12) (hv : v.val ∉ heart) : degree comb v.val = 1 :=
  exteriorIsLeaf (combAntidirected v) (h v hv)

theorem noFourVertexHeart (heart : List Nat) (hLength : heart.length = 4)
    (h : ∀ v : Fin 12, v.val ∉ heart → indegree comb v.val = 1 ∨ outdegree comb v.val = 1) : False := by
  have internal : ∀ v : Fin 6, degree comb v.val ≠ 1 := by decide
  have sub : List.range 6 ⊆ heart := by
    intro v hv
    have small : v < 6 := List.mem_range.mp hv
    by_cases present : v ∈ heart
    · exact present
    · exact (internal ⟨v, small⟩ (outsideCombHasDegreeOne heart h ⟨v, by omega⟩ present)).elim
  have lower := (by decide : (List.range 6).Nodup).length_le_of_subset sub
  simp only [List.length_range, hLength] at lower
  omega

theorem combCannotHaveSevenLeaves (other : List (Nat × Nat))
    (hIso : (leaves other).length = (leaves comb).length) : (leaves other).length ≠ 7 := by
  rw [hIso, combLeaves]
  decide

def hostArc (u v : Fin 22) : Bool :=
  let d := (v.val + 22 - u.val) % 22
  let firstHalf := decide (u.val < 11 ∧ (u.val < 3 ∨ 8 ≤ u.val))
  let switchedHalf := decide (14 ≤ u.val ∧ u.val ≤ 18)
  let initial := decide (0 < d ∧ (d ≤ 10 ∨ d = 11 ∧ (firstHalf = true ∨ switchedHalf = true)))
  let flipped := (u.val == 0 && decide (3 ≤ v.val ∧ v.val ≤ 7)) ||
    (v.val == 0 && decide (3 ≤ u.val ∧ u.val ≤ 7))
  if flipped then !initial else initial

def hostOut (u : Fin 22) : Nat := (List.finRange 22).countP (hostArc u)
def hostIn (u : Fin 22) : Nat := (List.finRange 22).countP fun v => hostArc v u

theorem hostIsTournament : (∀ u, hostArc u u = false) ∧
    (∀ u v, u ≠ v → hostArc u v = !(hostArc v u)) := by decide

theorem hostExactSix : (∀ u, 6 ≤ hostOut u ∧ 6 ≤ hostIn u) ∧ hostOut 0 = 6 := by decide

theorem hostScores :
    ((List.finRange 22).map hostOut).count 6 = 1 ∧
    ((List.finRange 22).map hostOut).count 10 = 6 ∧
    ((List.finRange 22).map hostOut).count 11 = 15 := by decide

theorem hostCycleAndShortcuts : ∀ u v : Fin 22,
    (v.val + 22 - u.val) % 22 = 1 ∨ (v.val + 22 - u.val) % 22 = 2 →
    hostArc u v = true := by decide

#print axioms leafCases
#print axioms combDegrees
#print axioms combLeaves
#print axioms combAntidirected
#print axioms outsideCombHasDegreeOne
#print axioms noFourVertexHeart
#print axioms combCannotHaveSevenLeaves
#print axioms hostIsTournament
#print axioms hostExactSix
#print axioms hostScores
#print axioms hostCycleAndShortcuts

end SumnerOrderTwelve
```
