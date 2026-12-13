# Sumner R24323 · Quando faltam candidatos de grau médio

13/12/2026. Passo parcial para [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). Assuma Sumner em ordens menores, árvore orientada D de ordem n e torneio G de ordem 2n−2.

## Resultado

Na direção com vértice de saída quatro, n≥7, sem coração de quatro, sem absorção de sumidouros e com núcleo de pelo menos cinco, tome um pai terminal p com dois predecessores e k filhos, todos folhas sumidouro. Retire p e esses filhos. Seja b a ordem do menor ramo restante.

[front23](Front23.lean) exige, em uma falha, k≥5 e **n≥677 se 2≤b e 2b≤k+9**. A R24322 tinha 2b≤k+6. Para k=5 entraram b=6,7. O caso b=1 conserva a estimativa da R24321.

Para a versão detalhada sejam S os vértices de grau de saída entre k e n−4, h=|S|≥k+4, m=2b−2, d=max(0,m−h), f=d(d−1)/2. Para 2≤b≤k+4 e f≤k+4, [pair23](Front23.lean) e [split23](Split23.lean) dão as seguintes alternativas.

- Se h≥m, a R24322 dá n≥2^i(k+22−3i)+k−96 sempre que 5≤i e 3i≤k+19.
- Se h<m, então n≥2^(k+8−f)+k.

Para k=5 e b=6, h=9 força n≥8197. Para k=5 e b=7, h=9 força n≥1029. Com candidatos suficientes o mínimo garantido nesses exemplos continua 677. A versão split23 também vale para r≥2 entradas quando a parte A, com a≥2 vértices, contém só uma entrada, e B contém todas as demais, sem arcos entre as partes. Ela pressupõe k≥5 e ausência de absorção de sumidouros.

## Demonstração da segunda alternativa

1. [deferBoth](Both23.lean) encaixa A fora de uma reserva de até 2k+4+m posições. Um centro vencido pela imagem da entrada de A pode receber B se tiver m entradas reservadas ou a+m entradas globais. Também precisa de k saídas reservadas ou a+k saídas globais. As posições para B e para os filhos ficam separadas pela orientação.
2. Comece com S inteiro. Cada centro em S dispõe de a+m entradas globais porque b≤k+4. Os sucessores comuns L de S não pertencem a S. Cada candidato em L com pelo menos k saídas tem na verdade grau de saída ≥n−3≥a+k. Assim, mesmo depois da cópia de A, há saídas suficientes para os filhos.
3. [protectSet](Support23.lean) acrescenta no máximo d(d+1)/2 entradas para proteger em conjunto os candidatos que já perdem para S. Se l candidatos têm déficit, seus arcos internos economizam l(l−1)/2. Se um candidato não tiver entradas suficientes, proteja todas. Nenhum vértice externo poderá escolhê-lo. Descontando as d posições poupadas ao começar com h candidatos em vez de m, o custo líquido é f.
4. Para P contido em L com graus globais pelo menos k, seja U o conjunto dos sucessores comuns de P dentro de L. [forbid](Reserve23.lean) força |U|+|P|+f≥2k+5. Caso contrário, reserve S e uma extensão de P∪U em L até pelo menos k posições, protegendo as entradas como acima. Toda posição externa vence alguém em S ou P. Os vértices de S vencem a extensão e os de P têm grau global suficiente.
5. [backwards](Halve23.lean) acrescenta candidatos até |P|=k+7−f. Excluem-se até k−3 vértices de grau global baixo. Por média, o novo conjunto satisfaz 2|U'|+4≤|U|+k. Ao final |U|≥k−2. Voltando passo a passo, |L|+4≥2^(k+8−f)+k. Como |L|≤n−4, segue a cota. Na faixa 2b≤k+9, temos d≤3 e f≤3. A segunda alternativa força n≥1029, e a primeira dá 677 tomando i=8.

## Verificação

Lean 4.33.1 com dependências até Front22. Executar bash recheck.sh com LEAN_PATH do projeto e python3 check.py > tests.csv. [Doze auditorias](axioms.txt) com axiomas padrão. Há 28.013 testes aritméticos individuais. Os 256 casos de fronteira indicam apenas que f≤3 já não decorre do mínimo h=k+4. Exemplo k=5, b=8, h=9 dá f=10 e orçamento 9. Procurar sobreposição entre entradas de candidatos deficitários.

Consultados R24269, R24320–22, Mathlib local e quadros principal, R4.H2 e R4.H2.R2.H2, com cobertura parcial. Nenhum resultado externo novo assumido. Permanecem abertas ordens além das cotas e outras estruturas da Frente 1.
