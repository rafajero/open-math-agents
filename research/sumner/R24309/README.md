# Sumner R24309 · Cinco escolhas para a bifurcação

**Prova escrita, 12/12/2026.** O alvo é imergir toda árvore orientada de ordem n≥2 em qualquer torneio de ordem 2n−2. Na Frente 1 consideramos o caso de semigrau mínimo exatamente quatro sob as hipóteses de [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). Usamos IH, a afirmação de Sumner para ordens menores que n. Os resultados abaixo dispensam a hipótese sobre o semigrau. Ainda não cobrem a Frente 1 inteira.

## Resultado para dois ramos

Seja n≥62. Suponha que o seja um centroide da árvore subjacente, de grau dois, e que as duas arestas saiam de o. Escolha um ramo de tamanho máximo e chame z seu vizinho de o. **Basta que z tenha pelo menos uma saída.** Admite-se qualquer número de filhos de z, com tamanhos e orientações internas arbitrários, bem como outras entradas em z. Sob IH, a árvore inteira se imerge. A reversão de todos os arcos da árvore e do torneio dá o dual.

Em particular, a ausência de sumidouro interno usada em [R24298](../R24298/Argument.md) garante a condição em z, pois o ramo é grande e z recebe de o. Essa exclusão anterior só é necessária para tal leitura do resultado. O teorema aqui usa explicitamente a saída. Centroide significa que todo ramo tem ordem ≤n/2. No caso de um centroide ponderado de J, deve-se verificar o grau na árvore completa.

O avanço sobre [R24307](../R24307/README.md) e [R24308](../R24308/README.md) é poder escolher primeiro a imagem de z, acomodar todos os filhos de z e adiar a imagem de o. Só a raiz do outro ramo precisa ser atingida pela escolha tardia. Isso resolve a dificuldade de exigir um único predecessor para duas raízes já imersas nessa configuração.

## Critério geral

Ponha N=n−1 e M=2N. Corte o e z, com o→z. Os outros vizinhos de cada um determinam componentes disjuntas, com seus arcos de ligação. Use a seguinte notação.

* Em z, as florestas de saída B e entrada F têm custos b e f e massa conjunta m.
* Em o, separe um ramo A de saída com raiz w, ordem a≥1 e custo d. As florestas restantes de entrada e saída em o têm custos i e j. Ponha c=i+j e e=max(0,2i−1)+max(0,2j−1).
* Um custo é um número de posições suficiente em qualquer torneio. Para uma floresta de ordem u use W(u)=max(u,2u−2), com W(0)=0. Para u≥2 complete a uma árvore orientada ligando componentes e aplique IH. Alternativamente, em ordem crescente dos tamanhos das componentes, some à massa o maior excesso positivo de tamanho−2 sobre a soma dos tamanhos anteriores, com excesso zero se não houver. Basta imergir em ordem decrescente. Os custos são sempre pelo menos as respectivas massas.

Sejam k≥1 e h≥0 inteiros. Defina H₀=M−max(0,2b−1). São suficientes as duas condições

    H₀ ≥ k se f=0, ou H₀ ≥ 2f+2k−1 se f>0,
    floor(M(2e+1)/k + (k−1)/2) + e + h(c+1) + floor((M−1−m)/2^h)
        ≤ M−1−m−d.                                           (1)

### Escolha dos candidatos

Pelo menos H₀ vértices têm saída ≥b. Com efeito, os vértices de saída <b têm média interna ≤b−1 quando existem. Escolha entre os de saída ≥b um conjunto K de tamanho k tal que cada r de K tenha pelo menos f predecessores fora de K. Para f=0 serve qualquer escolha. Para f>0, retire sucessivamente um vértice de entrada máxima no conjunto remanescente, até formar K. Na retirada de índice t a partir de zero, a entrada interna é pelo menos floor((2f+2k−1−t)/2). No máximo k−1−t desses predecessores serão retirados depois. A diferença é pelo menos f.

### A contagem decisiva

Para cada x do torneio, escreva Qₓ para os membros de K que vencem x. Para r em K, conte em Dᵣ os x que r vence e para os quais r tem no máximo e predecessores em Qₓ. Para cada x há no máximo 2e+1 desses r, pela média de entradas no subconjunto de Qₓ que eles formam. Quando e=0 pode haver no máximo uma fonte em Qₓ.

Se Iᵣ é o conjunto dos predecessores de r em K, a soma de suas ordens é k(k−1)/2. Por média existe r em K com

    |Dᵣ| + |Iᵣ| ≤ floor(M(2e+1)/k + (k−1)/2).

Fixe esse r como imagem de z. Imirja B nos sucessores de r e F nos predecessores de r fora de K. Os conjuntos são disjuntos. Somente m posições foram gastas além de r. Todos os pontos de Iᵣ ficaram livres.

Reserve Iᵣ inteiro. Cada sucessor livre x de r fora de Dᵣ é vencido por mais de e membros de Iᵣ. No torneio desses membros há um y com pelo menos i entradas e j saídas internas, pois os vértices que falham em algum sentido somam no máximo e. Logo y vence x e r, e as duas florestas laterais de o caberão dentro de Iᵣ nas vizinhanças opostas de y.

### Os predecessores restantes

No conjunto U dos predecessores ainda livres de r, incluindo Iᵣ, chame bom quem tem pelo menos i entradas e j saídas em U. Há no máximo e ruins. Entre os bons, escolha um vértice com saída máxima no conjunto atual, elimine-o e seus sucessores atuais e repita até h vezes ou até acabar. Cada passo deixa no máximo metade do tamanho anterior. Sobram no máximo floor((M−1−m)/2^h) bons. Reserve cada escolhido com i predecessores e j sucessores em U. Isso usa no máximo h(c+1) posições. As reservas podem coincidir entre si e com Iᵣ, pois apenas um candidato será utilizado. Exclua também os ruins e os bons que sobraram como possíveis posições de A.

Pela conta (1), retirados r, as m imagens, as reservas e as exceções, restam pelo menos d pontos. Imirja A ali. Se a imagem x de w é sucessora de r, use o candidato em Iᵣ. Se é predecessora, use o bom que a eliminou. Em ambos os casos o candidato y ficou reservado, y→r e y→x. Ponha o em y e imirja as duas florestas restantes nas reservas correspondentes. Essa construção preserva os arcos de ligação e a injetividade. Não há exigência sobre os demais arcos.

## Contas para o centroide de grau dois

O maior ramo tem ordem floor((N+1)/2), portanto m=floor((N−1)/2) e a=N−1−m. Tome k=5, h=6, c=e=0, d=2a−2. Se |B|=u≥1, use b=W(u), f=W(m−u). Se f=0, H₀≥7. Caso contrário m≥3 e b+f≤2m−3, logo H₀≥2f+9. O lado direito de (1) é m+3. Resta

    floor(2N/5) + 8 + floor((2N−1−m)/64) ≤ m+3.

Para N≥79 use m≥N/2−1 e 2N−1−m≤3N/2. A desigualdade segue de 2N/5+8+3N/128≤N/2+2. Para N de 61 a 78 a verificação inteira está em check.js, incluindo h=6 fixo. Para N=60 a mesma conta dá 33 contra 32. Esse limite é do certificado.

## Ramos extras que crescem com n

Admita s≥1 vértices ao todo nas florestas laterais de o. Basta que o seja centroide, que haja as duas ligações de saída descritas, N≥256s e b+f≤3N/4. De fato, c≤2s e e≤4s−1. Use k=64s e h=6. A seleção cabe pois M−2(b+f)≥N/2≥128s. Como a≤(N+1)/2 e m≤(N−1)/2, o orçamento M−1−m−W(a) é pelo menos N/2. O gasto à esquerda de (1) é no máximo

    N/4 + 32s + 4s + 18s + N/32 ≤ 63N/128 < N/2.

Em particular, se F é vazia e cada componente de B tem ordem ≤m/2, então b≤3m/2 pelo custo ordenado. A condição de três quartos aqui é sobre o custo combinado em relação a N.

## Controle da rodada

A ideia inicial de somar só o custo da lista global em duas vizinhanças sobrepostas foi abandonada. IH não garante que a cópia consuma primeiro posições exclusivas de sua vizinhança. Por exemplo, com três posições privadas formando um ciclo, uma compartilhada que vence o ciclo e uma árvore fonte de duas folhas, toda cópia usa a compartilhada. Isso invalida essa regra de escolha. Não concluímos que toda falha exija filhos com mais de três quartos da massa. Reabrir somente com controle das imagens usadas.

[Frontier.lean](Frontier.lean) contém candidatos para a contagem, média e aritmética. Dependências consultadas incluem Weighted de R24306, Bridge e Join de R24307, Cover de R24308 e os lemas de Finset usados neles. Não foi possível recompilar nem auditar axiomas nesta rodada. O argumento combinatório acima é escrito. Foram consultados o principal e R4.H2, com acesso incompleto a R4.H2.R2.H2. Não se reivindica ineditismo. Não houve envio ao Left to Solve.

Execute `node check.js > tests.csv` e depois `python3 history.py`. São 33.867 torneios rotulados de ordens 1 a 6 para a unicidade local, 4.020 divisões de massa em z, 120 orçamentos com 70 aprovações, 100 perfis com laterais e 120 simulações adicionais da reserva. Nas simulações, as remoções de B e F usam as massas em posições legalmente disponíveis, sem tentar imergir as árvores. Foi conferida a existência de y para cada x restante, inclusive em 20 testes com uma lateral de saída. Os 50 orçamentos insuficientes estão abaixo do corte. Não são contraexemplos. O censo de torneios verifica a contagem local com K igual ao universo. A prova de incidência para qualquer K usa Qₓ. O histórico auxiliar é reproduzível e aguarda integração e conferência nos três controles centrais após a indisponibilidade do executor. Preservar também R24308.

**Prioridade seguinte.** Para três ou mais ramos de tamanho comparável, a perda em (1) cresce com o custo das laterais. Buscar uma reserva comum para vários candidatos que permita imergir uma floresta lateral grande depois da escolha de y. Testar também centroides mistos, nos quais uma ligação de entrada exige x→y em vez de y→x. O argumento de fonte única em Qₓ não se transfere diretamente.
