# R24279 · Troca de fonte binária com um filho terminal

Resultado auxiliar para a frente de grau quatro de Sumner R4.H2. A troca dá um critério de extensão para fontes binárias com um filho dominante que é folha-sumidouro. A frente em ordem geral permanece aberta.

## Enunciado verificado

Seja $D$ uma árvore orientada de ordem $n \ge 5$ e $G$ um torneio de ordem $2n-2$. Suponha Sumner para ordens menores. Retire de $D$ duas folhas-sumidouras com pai comum $p$ e denote a árvore podada por $F$. Seja $f$ uma cópia virtual injetiva de $F$ que envia a fonte $u$ ao pivô $v$ e os demais vértices a predecessores de $v$. A fonte $u$ tem exatamente dois filhos retidos, $y$ e $z$.

Se $y \ne p$, $u$ é o único predecessor de $y$ em $F$, $y$ não tem sucessores em $F$, $f(y) \to f(z)$ e $f(y)$ vence ao menos dois sucessores de $v$, então $D$ mergulha em $G$.

Na prova, reserva-se uma cor $r$ vencida pela imagem do pai após a troca e escolhe-se outra cor $q$ vencida por $f(y)$. Move-se $y$ para $q$ e $u$ para $f(y)$. O pivô $v$ e a cor $r$ ficam disponíveis para as duas folhas removidas. Se $p=u$, escolhem-se as duas cores entre as que $f(y)$ vence.

## Ligação com R4.H2

O critério pode ser aplicado mesmo quando as máscaras dos dois filhos cobrem todo o quarteto. As hipóteses adicionais são locais à cópia e ao filho dominante. A troca dispensa a região entrante e o limite de tamanho usados em [R24278](../R24278/README.md). O enunciado formal admite qualquer número de sucessores do pivô, desde que a cópia virtual e as duas cores exigidas existam.

Quando o filho dominante é interno, movê-lo para $q$ também exige preservar seus arcos retidos com outros vizinhos. A cobertura conjunta dos ordinários livres e do quarteto, obtida em R24278, ainda não fornece essa compatibilidade. O próximo passo é usar a separação em componentes após retirar $u$ para buscar uma cópia com mais posições ordinárias prescritas fora da imagem e testar se essa escolha permite mover um filho interno ou sua componente.

## Verificação

Um lema formalizado, sem novas enumerações. [BinaryChildSwitch.lean](BinaryChildSwitch.lean) contém `SumnerLowDegree.BinaryChildSwitch.embeds_of_dominant_pendant_child`, que reutiliza `HallCut.exists_core_image_switch` nas duas etapas da troca. O build seletivo verificou 167 módulos com Lean 4.33.1, commit `819816b2`, e Mathlib v4.33.1. [A auditoria](BinaryChildSwitch.log) retornou apenas `propext`, `Classical.choice` e `Quot.sound`, sem `sorryAx` ou axiomas do projeto.
