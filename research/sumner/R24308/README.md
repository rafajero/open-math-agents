# Sumner R24308 · Reserva linear para uma ligação com ramos laterais

**Estado em 12/12/2026.** A Frente 1 continua aberta. O objetivo de Sumner é a imersão de toda árvore orientada de ordem n≥2 em qualquer torneio de ordem 2n−2. Na Frente 1 valem as hipóteses de [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2), incluindo a indução nas ordens menores (IH), e semigrau mínimo exatamente quatro. A nova redução usa IH. O lema de reserva dispensa a hipótese de grau.

## 1. O que um eventual contraexemplo precisa evitar

Considere um caminho o→z→w. Corte o e z e classifique as componentes pelos arcos de ligação.

* Em o, chame as florestas de entrada e de saída de E e A, com custos f e a. Exclua o ramo que começa em z.
* Em z, separe a componente B que contém w, de custo b. As demais componentes em z têm massa total s e custos k na entrada e l na saída.
* O custo é qualquer número de posições que garanta a imersão em todo torneio desse tamanho. Para uma floresta própria com componentes de tamanhos ordenados j, basta a massa mais o maior excesso positivo de j−2 sobre a massa estritamente anterior na lista, ou só a massa se não houver excesso. Coloque as maiores primeiro por IH e use uma posição para uma componente unitária. Para Lean utiliza-se FitsAvailableRoom da R24273.

Ponha N=n−1−f, p=a+s+1 e c=k+l+1. Uma condição suficiente para a imersão é

    p ≤ N   e   b + 12c ≤ N−1−|E|.

A mesma conclusão vale por reversão simultânea. Logo um contraexemplo precisa violar pelo menos uma desigualdade em **cada** caminho e em ambos os sentidos globais. A condição numérica mais fina da seção 2 pode substituir 12c. As alternativas de R24307, em particular half_tree no caminho simples, continuam úteis. Nada aqui demonstra que todo residual tem um caminho adequado.

**Especialização puramente estrutural.** Suponha o fonte, |B|=d≥2 e cada outro ramo em o de ordem ≤d+2. Então a≤n−2−s, pois |A|=n−2−d−s. Como b≤2d−2 e k+l≤2s, basta

    2d + 24s + 12 ≤ n.

Nenhuma orientação interna em A, B ou nas componentes laterais é prescrita. A comparação relevante é linear no tamanho das laterais, mesmo se os custos individuais forem grandes.

## 2. Reserva para um conjunto pequeno de candidatos

**Prova escrita.** Seja S um torneio com 2N vértices. Escolha y de grau de saída máximo D, W seus sucessores, X seus predecessores. Por média D≥N. Em W, considere bons os pontos com pelo menos k entradas e l saídas internas. Denote o conjunto por G e sua ordem por g. Há no máximo e=max(0,2k−1)+max(0,2l−1) pontos ruins. De fato, os de grau abaixo de k no sentido em questão têm, mesmo entre si, média abaixo de k e graus no máximo k−1. Use e<N.

**Cobrir X.** Seja U⊆X o conjunto ainda sem cobertura, de ordem x. Cada v em U vence y. O grau máximo implica que v recebe de pelo menos 1+d⁺_U(v) membros de W. No máximo e desses membros são ruins. Portanto

    2 Σ_{r em G} |N⁺(r) ∩ U| ≥ x(x+1) − 2ex.

Escolha em G um ponto que vença o maior número de elementos de U. Se o novo tamanho é x', então

    0 ≤ x' ≤ x,      x(x+1) ≤ 2ex + 2g(x−x').

Parta de x₀=2N−1−D. Após t etapas, use um majorante u para todos os valores finais dessa recorrência (Safe em Cover.lean). Pode-se substituir g por D. Para D fixo, o maior próximo valor é

    F(x) = min(x, floor(x(2D+2e−1−x)/(2D))).

A função é não decrescente nos inteiros de 0 a D, pois a diferença dos numeradores consecutivos é 2(D+e−1−x) para x<D. A iteração do máximo dá um majorante válido. A lista pode repetir um ponto se não houver progresso.

**Cobrir G.** Em cada um de h passos escolha um ponto de grau de saída máximo no restante de G e remova esse ponto e suas vitórias. Restam no máximo floor(g/2^h) pontos. Se o restante acabar, pare antes.

**Construir P.** Para cada um dos no máximo t+h candidatos usados, inclua em P o próprio ponto, k predecessores e l sucessores em W. Inclua também todos os ruins e o restante de G. Complete a pelo menos p pontos de W, com p≤N. Temos

    |P| ≤ max(p, (t+h)c + e + floor(g/2^h)).

Cada vértice de W fora de P recebe de um candidato porque os ruins e o restante foram incluídos. Em X ficam no máximo u exceções. Assim existe Z disjunto de P e de y, de tamanho b, se

    max(p, (t+h)c + e + floor(g/2^h)) + u + b ≤ 2N−1.       (★)

Cada ponto de Z recebe de um candidato r em P que tem k predecessores e l sucessores em P. Basta achar t,h para cada D e g permitido. Substituir p por N e g por D em (★) e na recorrência dá o teste mais conservador utilizado no programa.

**Cota linear uniforme.** Se N≥12c tome h=4 e t=floor(N/(2c))−3. O segundo termo do máximo é ≤N/2+c+2c+N/8≤N. Defina v=max(0,x−2e). Então

    v' ≤ v−v²/(4N).

Se v=0 isto segue da monotonicidade da sequência. Para v>0, a redução é pelo menos x(x+1−2e)/(2g)≥v²/(4N), e v≤N. Enquanto positivo, o inverso de v aumenta em pelo menos 1/(4N) a cada passo. Logo v_t≤4N/(t+4)<8c, pois v₀≤N. Assim x_t≤2e+8c≤12c. A condição da seção 1 garante N≥12c e espaço suficiente inclusive para |E| posições adicionais.

## 3. Composição das imersões

No torneio original retire da seleção de S os vértices com menos de f entradas totais. São no máximo 2f−1 se f>0 e nenhum se f=0. Escolha S de ordem 2N nos restantes. Para (★), substitua b por b+|E|. Após obter y,P,Z, imirja E entre os predecessores de y no torneio original. Não há colisão com P. Retire de Z as imagens usadas, no máximo |E|. Imirja B no restante, observando a imagem de w. Escolha só agora o candidato r que a vence, colocando z em r. Imirja as duas florestas laterais nas respectivas vizinhanças em P. São disjuntas e não contêm r. Sobram em P pelo menos p−1−s=a posições, todas vencidas por y, onde cabe A. As ligações ficam corretas. O argumento funciona inclusive quando algum dos lados é vazio.

## 4. Família que gerou as 144 pendências

Na notação da [R24307](../R24307/README.md), para todo q≥26, considere ao menos duas cópias de (16,22,q) e controles (23,1,5) e (1,4,30). Em cada cópia, no primeiro vértice após o, ponha i folhas de entrada e j de saída, com 0≤i,j≤15, iguais em todas as cópias. Uma tripla (d,p,q) é um caminho de d arcos a partir de o seguido por dois filhos, cada qual com p folhas entrando e q saindo. **Sob IH e semigrau mínimo pelo menos quatro, a família inteira se imerge.** Prova escrita com subcaso aritmético finito.

O ramo grande tem ordem r=62+2q+i+j. Se há K cópias, N=n−1=Kr+108, A tem massa N−r e todas as peças têm ordem ≤r. Logo a≤N−2. Para K=2, de forma mais precisa, a≤max(2r−2,r+142), pois os controles têm ordens 37 e 71 e juntos consomem 108 posições, com custo total ≤142. De fato r≥114 e i+j≤30 dão max(2r−2,r+142)+i+j+1≤N. O custo padrão de B é 4q+120. Os custos laterais são i,j.

* Na R24307, m é o teto da metade da soma de 2i+1 se i≥4 e 2j−1 se j≥5, omitindo termos inativos. A perda adicional da reserva é T=i(i+1)/2+j(j+1)/2. Para K≥3, o pior orçamento de B é N−1−m−T. Mesmo com i=j=15, este é ≥4q+120 para q≥26. Para A, coloque os K−1 outros braços grandes antes dos controles. O custo no último braço grande é (K−2)r+2r−2=Kr−2, e o dos controles é ≤(K−1)r+142. Ambos cabem em N−1−m−i−j, pois m+i+j≤60 e r≥114. Isso também vale para K=2.
* Para K=2 e q≥200, a largura 4q+21 de R24307 para B basta, porque N−1−m−T≥4q+21. Aqui se usa a extensão escrita de Handle.lean.
* Para K=2 e 26≤q≤199, 36.192 dos 44.544 perfis passam diretamente em R24307. Nos 8.352 outros perfis, (★) cobre todos os D possíveis. O script calcula 6.102.528 pares perfil/grau, com cache para parâmetros equivalentes. Uma segunda conta agrupa até quatro graus por vez e usa o maior D do grupo e o maior x₀ (dado pelo menor D). Isso é válido por monotonicidade em D e x. Foram 350.697 grupos após reaproveitamento. As duas verificações dão folga mínima 9. Não há enumeração de torneios aqui.

Na bateria original, os 144 casos sem certificado correspondem a q em {26,50,100}. São 74.208 pares perfil/grau já incluídos no teste maior. No perfil n=693 com i=j=15 o limite para perda é 171, a maior perda certificada é 159, a folga mínima é 12. Os 144 resultados constam de old144.csv. Em cada linha D,t,h e uncovered se referem a um grau de pior perda calculada.

## 5. Auditoria e continuidade

Execute `node check.js > profiles.csv` para regenerar os resultados. A pesquisa limita o número de escolhas para buscar certificados suficientes. Falhar nesse teste não provaria inexistência de outras escolhas.

O ambiente Lean 4.33.1 confirmou cross, outer e inner de Cover.lean, com #print axioms apenas propext, Classical.choice e Quot.sound. A máquina ficou offline. O texto de Cover.lean foi reconstruído a partir das operações da rodada. A cópia publicada precisa ser recompilada. Seats.lean e SparseJoin.lean são candidatos sem compilação confirmada, para a versão com o fonte. A cota linear, o caso com entradas em o e a aplicação aos parâmetros são provas escritas. Reutilize o cache da R24307 e compile Cover, Seats e SparseJoin nessa ordem. Não há prova formal da Frente 1 nem envio ao Left to Solve.

Consultados principal, página de R4.H2, R24298, R24306, R24307 e módulos de Mathlib sobre graus e conjuntos finitos. O acesso à página R4.H2.R2.H2 falhou. A cobertura externa é parcial. Nenhuma reivindicação de prioridade bibliográfica.

Próximo alvo de alta prioridade: classificar o núcleo mínimo das folhas-sumidouro com centroide ponderado de R24298 quando todos os caminhos falham nos dois orçamentos. Em particular, uma ligação sem uma cauda dominante pode ter dois filhos grandes que precisam simultaneamente do mesmo candidato. A cobertura individual de Z não garante esse predecessor comum. Testar uma condição para duas imagens de raiz antes de aplicar o mesmo argumento a várias caudas.

O executor desconectou antes de atualizar os controles centrais. batch.csv registra a leva e history.py prepara uma base auxiliar a partir do teste reproduzível. O importador ainda não foi executado. Na retomada, conferir a integridade e integrar os controles centrais, preservando a numeração R24308.
