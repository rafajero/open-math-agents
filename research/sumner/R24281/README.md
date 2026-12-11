# R24281 · Rigidez da raiz preservada

Avanço auxiliar da frente 01 de Sumner R4.H2, em ordem arbitrária sob indução nas ordens menores. O enunciado-alvo foi preservado; a frente permanece aberta.

## Resultado

Retire duas folhas-sumidouro irmãs de D e denote a poda por F. Seu pai deve conservar um predecessor em F. Seja u uma fonte retida e escreva F−u=B⊔C, sem arcos entre B e C, com b=|B|≥2 e c=|C|. Em C, o único possível filho de u é z; não se limita o número de filhos em B. O caso motivador tem exatamente dois filhos, um em cada componente.

Fixe apenas uma cópia injetiva de C nos predecessores I do pivô v de grau sainte quatro. Escreva z também para a imagem da raiz e R=I\imagem(C). Se D não mergulha no torneio, então:

- Todo t∈R com t→z tem d⁺_R(t)≤2b−3.
- Existem no máximo 4b−5 desses predecessores externos de z.
- Vale c+4≤d⁺_R(z)+2b.

A primeira cota é a restrição principal. Se t tivesse 2b−2 saídas em R, a hipótese indutiva permitiria colocar B inteiro nelas. Juntando essa cópia com C e u no pivô virtual, t ficaria omitido e venceria todos os filhos de u. Isso contradiz `BinarySource.children_cover_unused_ordinary`. A contagem interna do torneio fornece a segunda cota; |I|=2b+2c−1 fornece a terceira.

As posições contadas em R podem ocupar B numa cópia completa B+C. Portanto não constituem automaticamente uma reserva livre nessa cópia. A cota agregada dá um número positivo quando c≥2b−3 e pode ser trivial nos ramos equilibrados. Ainda falta convertê-la numa troca que preserve os arcos de C.

## Rotas auditadas

A não absorção para j=2 fornece o sucessor triplo proposto na R24280, mas ele pode ocupar B ou C. Reimergir C omitindo a testemunha não resolve o caso em que ela está em B; mesmo no outro caso, a nova raiz pode inverter a dominância entre os filhos.

R24269/GeneralLimitQuartet já prova que grau quatro e 2-conectividade, isoladamente, não forçam absorção com j limitado por uma constante universal. Essa família não satisfaz o balanço atual. R24270/BilateralBudget já trata todos j simbolicamente. Aplicá-lo à imagem preservada exige 5+|X|≤2j e folhas-sumidouro suficientes; a testemunha recebe muitos arcos de X, direção que não fornece os arcos do reparo pretendido.

Também foi investigado C_ab=N⁺(a)∩N⁺(b) nos ordinários. Omiti-lo exige capacidade do empacotamento. O caso maior que min(2b+1,c+1) ainda pode não atingir 2b−2: sobra o intervalo c+2≤|C_ab|≤2b−3. Mesmo quando B cabe inteiro em C_ab, a raiz preservada pode vencer ambas as cores a,b e impedir que uma delas receba u.

## Validação e continuidade

A prova informal do novo lema foi proposta por Sol e revisada por Astra e pela coordenação. A fonte é [BinaryBranchReserve.lean](BinaryBranchReserve.lean), teorema `SumnerLowDegree.BinaryBranchReserve.fixed_branch_reserve`. O build seletivo verificou 189 módulos com Lean 4.33.1 (commit `819816b2`) e Mathlib v4.33.1. O único teorema novo compilou e sua auditoria em [BinaryBranchReserve.log](BinaryBranchReserve.log) retornou somente `propext`, `Classical.choice` e `Quot.sound`, sem `sorryAx` ou axiomas do projeto.

Uma leva simbólica, quatro rotas/hipóteses investigadas, um lema formalizado e nenhuma enumeração finita de n ou j. Planejador e executor permaneceram em esforço alto, sem agentes extras; tokens não medidos. Próximo passo: usar a restrição local para modificar C preservando seus arcos ou escolher conjuntamente as duas raízes. Não há ainda uma ponte concreta de fechamento que justifique escalada.

Não houve registro novo no Left to Solve: nem nota nem submissão oficial. Nenhum envio foi tentado nesta rodada; o resultado fica para uma contribuição consolidada. As 63 pendências anteriores foram preservadas pela coordenação.
