# Sumner R24311 · Três ramos de tamanhos comparáveis

**12/12/2026.** O alvo continua sendo a conjectura de Sumner para toda árvore orientada de ordem n≥2 e todo torneio de ordem 2n−2. Esta é uma contribuição parcial sob a indução nas ordens menores (IH) da [redução R4](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). A Frente 1 trata do semigrau mínimo quatro. O resultado dispensa essa condição de grau.

## Teorema compilado

Suponha n≥39 358 e IH. Ao retirar o, separe os demais vértices da árvore em três partes não vazias A, B, C. Os únicos arcos que podem sair de uma parte ou ligar o às partes são as três ligações de o às raízes especificadas, todas orientadas de o para as raízes. Se

    n−1 ≤ 3|A|    e    2|A| ≤ n,

a árvore inteira se imerge em qualquer torneio de ordem 2n−2. As orientações internas são arbitrárias. O dual vale para as três ligações apontando para o. Em particular, para um centroide de grau três que seja fonte ou sumidouro, tome A como o maior ramo. Também vale fora do centroide se algum ramo satisfizer as duas desigualdades.

[Embed.lean](Embed.lean) define Fork e prova SumnerLowDegree.Triple.embeds com conclusão Embeds D G. [Sink.lean](Sink.lean) prova sink por reversão. O uso de um centroide é um corolário imediato escrito da partição explícita. A faixa inferior e centros de orientação mista permanecem fora do teorema geral desta rodada. O limite é suficiente, sem afirmação de otimalidade.

## Demonstração

Escreva M=2n−2, a=|A|, b=|B|, c=|C|, k=4373. Uma parte de ordem u pode ser imersa em quaisquer 2u posições pela redução oficial embeds_induced_forest_of_ih. Guardamos apenas as u posições efetivamente usadas e a imagem da raiz. Essa é a propriedade Supply. Uma cópia não precisa ocupar posições prescritas.

**1. Escolher uma reserva P.** Para x,y fixos, marque r fora de P se r vence x e y e nenhum ponto de P vence simultaneamente r,x,y. Ao variar P de ordem k e r marcado, o mapa (P,r) ↦ P∪{r} é injetivo. De fato, no conjunto obtido, entre os pontos que vencem x e y, r não tem predecessor. Duas fontes seriam impossíveis. Logo há no máximo binom(M,k+1) pares marcados para cada par ordenado x,y.

Defina o custo de (r,x,y) como a soma das três marcações possíveis, uma por primeiro vértice. Por média sobre P, alguma reserva satisfaz

    (k+1) Σ custo(r,x,y) ≤ 3M²(M−k).

Se x e y estiverem do mesmo lado de r, isto é, r vence ambos ou perde para ambos, os três pontos distintos formam uma tripla transitiva. Sem predecessor comum em P, seu custo é positivo. Uma tripla cíclica escapa à contagem. Por isso é necessário controlar os lados.

**2. Escolher o primeiro ramo.** Ponha t=floor(M/18), h=floor(M/36). Para M≥18k e 4a≤M+2,

    3M²(M−k) < (k+1)(M−k−2a+1)(t+1)(h+1).

Basta usar M−k−2a+1≥4M/9 e 4374·4/(9·18·36)=3. Logo pelo menos 2a vértices fora de P têm soma de custos sobre x,y inferior a (t+1)(h+1). Imirja A ali, com raiz r. Descarte, além de P e da cópia, os no máximo t pontos x com soma sobre y maior que h. O conjunto W restante tem pelo menos 2b+2c+2h posições, pois k+t+2h≤M/6≤a.

**3. Escolher as outras duas raízes.** Divida W em duas cores pela orientação do arco com r. Chame de proibidos os pares distintos da mesma cor que, com r, não têm predecessor comum em P. Cada ponto tem no máximo h parceiros proibidos. [Choice.lean](Choice.lean) prova o seguinte argumento para quaisquer duas famílias com a propriedade Supply.

* Se existem cópias de C com raízes de cores diferentes, guarde uma de cada cor. Imirja B evitando as duas cópias e os parceiros proibidos de ambas as raízes. Sobram pelo menos 2b posições para isso. Conserve só a cópia de C da cor da raiz de B. As duas opções de C podem se sobrepor.
* Se toda cópia de C tem raiz da mesma cor, a cor oposta tem menos de 2c posições. Imirja B na cor obrigatória e depois C evitando B e os parceiros proibidos da raiz de B. Novamente há espaço.

Em ambos os casos, um ponto de P vence as três raízes. Use-o como imagem de o. A injetividade e os arcos da árvore inteira são verificados em Lean.

## Extensão escrita para ramos laterais

Além de A, B, C com as mesmas três ligações de saída, admita s vértices em quaisquer outros ramos ligados a o, de ambos os sentidos. Sejam i,j custos de imersão das florestas laterais de entrada e saída. Pode-se usar duas vezes a massa de cada uma sob IH. Ponha e=max(0,2i−1)+max(0,2j−1), k=4374(2e+1)−1. Bastam

    M≥18k,    4a≤M+2,    a+2s≥M/6.

Marque quando houver no máximo e predecessores comuns em P. Cada fibra do mapa de inserção tem agora tamanho no máximo 2e+1 pela média interna de entradas no conjunto dos possíveis primeiros vértices, tal como em [R24309](../R24309/Frontier.lean). O fator 2e+1 cancela com o aumento de k+1. O cálculo do espaço usa M=2(a+b+c+s). A mesma escolha por cores fornece mais de e predecessores comuns em P. Nesse conjunto, no máximo e pontos falham em ter i entradas e j saídas internas. Um dos demais recebe o e permite acomodar as duas florestas em conjuntos disjuntos. A conclusão admite s crescendo linearmente com n. Esta extensão não integra os enunciados Lean da rodada.

## Auditoria e limites

A tentativa de cobrir toda tripla pela injeção falha no ciclo dirigido de três vértices. Um exemplo maior substitui seus vértices por três torneios não vazios com arcos cíclicos uniformes. Uma escolha por bloco nunca tem predecessor comum. O lema das duas cores resolve exatamente a necessidade de evitar tais triplas.

Lean 4.33.1, Mathlib v4.33.1 e dependências de Frontier da R24309 no LEAN_PATH. Execute `bash recheck.sh`. O diretório checked recebe os objetos e os logs. [Axiomas](axioms.txt) contém as onze consultas, apenas propext, Classical.choice e Quot.sound no conjunto. Execute `python3 check.py > tests.csv` para reproduzir 1 096 testes locais em torneios rotulados de ordens 3 a 5 e 10 000 testes de orçamento. As colunas locais são ordem, número de verificações de unicidade, triplas ordenadas transitivas e cíclicas sem predecessor. As colunas de orçamento são os extremos de a e as duas folgas. Os testes não são um censo de imersões.

Consultados a redução R4, R24307–R24310, a Mathlib sobre somas, subconjuntos e coeficientes binomiais, o principal e os quadros de R4.H2 e R4.H2.R2.H2. A cobertura das notas públicas é parcial. Nenhuma reivindicação de prioridade. Próxima prioridade para os centros mistos, nos quais a orientação relativa das duas raízes deixa de garantir um candidato comum com o terceiro sinal prescrito.
