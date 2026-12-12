# Sumner R24300 · Braços de comprimento comum com folhas mistas

**Resultado escrito.** Uma raiz emite k≥1 caminhos dirigidos, disjuntos exceto na raiz, de comprimento comum d≥1. Na ponta i acrescente pᵢ≥1 folhas apontando para ela e qᵢ≥1 folhas recebendo dela. Para toda escolha desses inteiros, a árvore de ordem n se imerge em qualquer torneio de ordem 2n−2. Vale a reversão simultânea. A prova dispensa indução e semigrau. A Frente 1 geral permanece aberta. A consulta ao [principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) e a [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) às 16h38 UTC de 12/12/2026 não indicou solução.

## Por que desaparece o limite de comprimento

Escreva D=kd, P=Σpᵢ e Q=Σqᵢ. Em [Argument.md](Argument.md) estão as provas e a generalização parcial para comprimentos distintos. As três alternativas são suficientes.

* Q≤2P. Coloque os caminhos e todas as folhas-sumidouro no sufixo pelo [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167). Ao processar as pontas atribua primeiro os pares com qᵢ≤2pᵢ. Em cada segmento inicial, as folhas-fonte já excluídas de uma demanda de Hall compensam as posições gastas em folhas-sumidouro. Só o comprimento comum permite permutar livremente esses pares entre todos os braços pelo argumento dado.
* D≤2Q. Coloque os caminhos e atribua as maiores cargas de saída às pontas mais tardias. Cada segmento final paga pelos vértices de caminho restantes. Aplique [a reserva de R24299](../R24299/Reserva.md).
* Caso contrário D>2Q>4P. A [expansão de R24298](../R24298/Argument.md) na raiz já basta. A condição usada é D≥2Σ(pᵢ−1).

Isso resolve a árvore de 336 vértices da R24299. São cinco braços de comprimento 30 com 30 folhas-fonte e sete folhas-sumidouro por ponta. Na primeira alternativa, P=150, Q=35 e D=150. Ficam 450 posições livres no início e 220 para a cópia crescente, totalizando 670.

## O que o Lean verifica

Lean 4.33.1 do projeto, dez lemas públicos auditados em quatro módulos, apenas propext, Classical.choice e Quot.sound. Sem nova dependência. Compilar Early, depois Groups. Ordering e Retention podem ser compilados separadamente com as dependências da R24299.

* [Early.lean](Early.lean) conclui Embeds a partir de uma cópia com as condições de prefixo e contagem das posições anteriores. [Groups.lean](Groups.lean) deduz a condição de contagem com cobrança local de duas posições por folha-fonte.
* [Ordering.lean](Ordering.lean) formaliza as desigualdades de segmentos sob as hipóteses de ordenação e a disjunção numérica das três alternativas.
* [Retention.lean](Retention.lean) prova Hall inicial, o limite de bloqueios e a incompatibilidade com a falha da passagem de entrada, sob as hipóteses formais de corte e contagem.

O teorema sobre as árvores é uma prova escrita. A construção gulosa, a atribuição adaptativa dos pares, a construção dos cortes e a composição das três vias ainda não foram formalizadas de ponta a ponta. Não se reivindica prioridade bibliográfica.

## Teste de alcance e limite

[check.py](check.py) enumera perfis ordenados com duas cópias de (d,p,q) e três cópias de outro triplo, permitindo igualdade. Os comprimentos são 1,3,7,15,30, os valores de p são 1,4,12,30 e os de q são 2,7,15,30. Dos 6.400 perfis, 6.155 satisfazem a condição numérica n+4≤3 vezes o número de folhas. Cada um tem cinco pontas com entrada e saída maiores que um, excluindo coração de quatro. Os testes avaliam as condições suficientes e não enumeram torneios.

Foram cobertos 5.851 perfis, incluindo todos os 1.214 de comprimento comum. Sete dos 5.851 dependem do teste refinado de atraso entre braços. Restam 304 fora dessas cotas, sem conclusão sobre não imersão. Os dados individuais estão em tests.jsonl, comprimidos no GitHub. Uma lacuna de menor ordem nessa amostra tem n=70, dois braços (7,12,2) e três (1,1,7). A expansão seletiva tem margem −9 e o teste de atraso tem excesso 6. O próximo alvo é combinar os pedidos dos braços curtos de alta saída e dos longos de alta entrada sem alterar a posição do bloco depois de escolher a cópia.
