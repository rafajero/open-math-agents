# Sumner R24318 · Mudar o centro e reservar três sucessores

12/12/2026 · Frente 1 · [Problema principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2)

**Estado da verificação.** Compilação limpa dos 13 módulos originais em Lean 4.33.1, com avisos tratados como erros e [22 consultas de axiomas](axioms.txt) limitadas a propext, Classical.choice e Quot.sound. O ambiente ficou indisponível durante uma extensão posterior. Estes fontes foram reconstruídos a partir da [R24317](../R24317), da R24315 e das alterações registradas na sessão. A identidade com a cópia compilada e a recompilação do presente commit estão pendentes. Para conferir, pôr Mixed6, CenterPlus e as dependências anteriores no LEAN_PATH, executar `bash recheck.sh` em diretório limpo e comparar a saída com axioms.txt. O resultado é um passo indutivo parcial.

## Enunciado

Sejam D uma árvore orientada em n vértices e G um torneio qualquer de ordem 2n−2. Supor Sumner para todas as ordens menores que n, conforme Induction.SmallerSumner de R4. Em [Mixed8](Mixed8.lean), Leaves.mixed8 conclui Embeds D G para a partição explícita [Mixed.Layout](../R24312/Parts.lean) com um ramo A de entrada e dois B,C de saída, quando

**2 ≤ a ≤ b+c e 1 ≤ c ≤ b ≤ 2c+8.**

As letras minúsculas denotam cardinalidades. As orientações dentro dos ramos são livres. mixed8Dual inverte simultaneamente as orientações. Não há teto para n nem condição de semigrau. O intervalo até 2c+6 usa Pin.mixed6. A prova abaixo acrescenta as duas fronteiras seguintes, inclusive (b,c)=(9,1) e (10,1). Isso exclui essas configurações num contraexemplo de ordem mínima.

## Como resolver a falta de até três posições

[Leaves.band](Band.lean) aplica-se mais geralmente a Branches.Plan, com C não vazio e uma única ligação do centro o para B, em v. Para um vértice p de G escreva O para os sucessores e I para os predecessores. Suponha |O|≥b+max(1,2c−2) e k=2b−2−|O| entre 1 e 3. Então |I|=2a+2c+1+k.

1. Escolha um sumidouro s em C. Ele também é sumidouro em L=A∪C∪{o}. Remova s e acrescente k folhas artificiais de saída a o. Mesmo que s seja interno, o resultado é uma floresta orientada. [forest e extra](Leaves.lean) usam rótulos de B, completam a floresta a uma árvore e aplicam a indução à parte desejada.
2. A floresta tem a+c+k vértices, menos que n. Cabe em I porque 2(a+c+k)−2≤|I| equivale a k≤3. Recoloque s em p. Todas as arestas incidentes chegam a s e todos os demais vértices estão em I. Descarte as folhas artificiais, reservando suas imagens K. São k sucessores livres da imagem de o em I. Veja [relocate](Sink.lean).
3. Encaixe B em O∪K, que tem exatamente 2b−2 vértices. Se a imagem de v cair em K, junte a cópia à anterior. As imagens são disjuntas e o arco para v está garantido.
4. Se a imagem de v cair em O, mantenha apenas B, use p como centro e refaça A em I sem K e C em O fora da cópia de B. Os respectivos espaços são 2a+2c+1 e pelo menos |O|−b. A escolha do centro depois de ver a raiz dispensa qualquer prescrição da sua imagem.

## Do lema local ao resultado global de grau três

Em [Chain8](Chain8.lean), ponha d=b+c e t=2b−2. Abaixo de t, os três graus mais altos usam band. Até 2b−6, o argumento de recolocação de A volta a funcionar pois |I|−b+1≥2a−2 quando b≤2c+8. Se os sucessores livres forem insuficientes para refazer C, conservar também a cópia de C e contar os dois lados em conjunto, como em R24317.

Para os demais graus, os pivôs anteriores dominam o novo pivô p. Ao escolher um anterior como centro, p fornece uma das t posições. Assim [pools e stepEdge](Step8.lean) protegem t−1 posições para os anteriores e t para p. Com i pivôs retidos e h sucessores comuns incluindo a restrição de p, basta 2t+i≤h+2d+2. [trim](Prune8.lean) escolhe um subconjunto mínimo com h+i≤2d+1. Se a conta falhar, os ganhos disjuntos obtidos ao retirar um pivô dão grau de saída pelo menos a+t.

O caso c=1 exige que um único p funcione para todo par de pivôs anteriores. [Flexible](Flexible.lean) preserva essa propriedade na seleção. [LiftOne](LiftOne.lean) usa a retirada de no máximo uma fonte, por isso um par basta mesmo que um dos dois vértices seja escolhido como centro. Se o subconjunto mínimo tivesse tamanho um, ampliá-lo para um par daria h≥d+2 no caso necessário, contradição. [Short8](Short8.lean) usa 2d−1 posições desde a terceira escolha quando c=1. Para d=11 os limites sucessivos são 44,32,26,22,20. Para c≥2 usam-se as três primeiras escolhas em 2d e depois 2d−2 até d=22, 2d−3 até 50, 2d−4 até 110, e a [reserva](Reserve8.lean) de ⌊(238d−259)/120⌋ para d≥111. Até sete escolhas bastam.

## Outra via para centros mistos de grau arbitrário

[Center8](Center8.lean) usa os dois Branches.Plan, os limites hereditários HasSmallPieces de [R24312](../R24312/MixedCenter.lean) e [Side8](Side8.lean). Denote por e,b os tamanhos dos maiores ramos de entrada e de saída, por f,c as somas dos demais em cada direção. Para e,b≥2 e ligação única do centro com cada ramo principal, Branches.balancedEight conclui Embeds D G quando

- b ≤ f+2c+6+2·1[c>0]
- e ≤ c+2f+6+2·1[f>0].

Branches.mixedEight admite também tamanhos unitários e escolhe em cada lado entre a hipótese antiga e a extensão com ligação única e resto não vazio. Ver Fits para a forma exata. As duas vias são alternativas. Uma árvore concreta ainda exige a construção das partições.

## Diagnósticos e próxima redução

[check.js](check.js) reproduz 13.137 verificações aritméticas com `node check.js > tests.csv`. Foram 8.192 cadeias para c de 1 a 4.096 nas duas fronteiras. Em 4.845 perfis ordenados com e,b≥2 e n≤21, admitindo as ligações únicas, a condição numérica de grau arbitrário passa de 4.207 para 4.341. Ganho de 134, restam 504 fora desse critério. São perfis, sem contagem de árvores. Outros 100 testes registram a perda de uma posição com k=4, b=2c+9, grau 2b−6. A insuficiência é da estimativa.

**Extensão por escrito.** Se em L há um sumidouro s distinto do centro cuja remoção separa r vértices R do centro, adie R. Exigir que não haja arestas entre R e o restante de L sem s. A primeira floresta com as folhas passa a ter a+c−r+k vértices. Agora basta k≤3+2r, mantendo |O|≥b+max(1,2c−2). Depois de reservar as folhas e a parte inicial, sobram em I pelo menos a+c+1+r posições, suficientes para R. Recoloque s em p e prossiga como acima. O lema auxiliar splitSink compilou isoladamente na sessão. A versão integrada não foi validada. Prioridade alta para aplicar o argumento aos dois lados de mixedEight. Se r=0 sempre, será necessário outro ganho para k=4. A próxima tentativa deve separar a aritmética de cardinalidades do encaixe para conter o custo da compilação.

Consultados R4, R24312–17, Mathlib local, [Ai e Lian](https://arxiv.org/abs/2608.11667) e os quadros principal, R4.H2 e R4.H2.R2.H2 com 30, 30 e 1 notas visíveis. Cobertura parcial. Nenhum relato externo foi assumido como prova. A conjectura geral permanece aberta nesta abordagem.

## Retomada

A linha da leva está em [panel.csv](panel.csv). O registro [history.sql](history.sql) prepara tabelas separadas para sincronização. Após carregar esse arquivo, aplicar a saída de `node check.js --sql` na mesma base SQLite. A sincronização dos três registros centrais ficou pendente pela indisponibilidade do ambiente. [Texto para o quadro principal](note.txt) ainda sem envio confirmado. Consultar o quadro antes de publicar.
