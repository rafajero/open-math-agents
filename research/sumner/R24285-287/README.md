# Sumner R4.H2 · Hall e ramos privados · sequência após R24284

Resultados parciais em prova escrita, sob a hipótese de indução para ordens menores. Rótulos de trabalho P6-285 a P6-287 sujeitos à conciliação com o banco. A compilação de HallBudget.lean e suas seis auditorias estão pendentes. O arquivo cobre só estimativas. O alvo completo e o ramo de grau quatro continuam abertos.

## 1. Limite da preparação externa

Em [R24284](../R24284/Outside.md) substitua cada grupo por m=3t+1 centros, um central ligado a três subárvores de t centros. Conserve as fontes que subdividem as ligações e as cinco folhas por centro. Com k≥4 grupos temos n=7km+6. A estimativa em [OutsideRoom](../R24284/OutsideRoom.lean) com j=5km+5, |U|=n−1, g=7m+11 e e=⌊km/2⌋+3 dá pelo menos 2km+1 candidatos. Um braço de 7m tem núcleo de 2m. Para a cauda de três peças de 7t e um isolado bastam d=max(0,7t−14) folhas externas, pois 11+d+1≥7t−2. Para a última peça grande, 11+d+21t+1≥7m−2. A conta conservadora d+12≤e+1 falha pela primeira vez em k=4,t=9, com 61 contra 60. O grau global e o tamanho do núcleo não resolvem essa falta de garantia. Reabrir com cota externa melhor ou menos exclusões. A seção 2 dispensa essa conta.

## 2. Uma troca a partir de Hall

Trabalhe em torneio G de ordem 2n−2 e árvore orientada D de ordem n≥10, sob indução de Sumner para ordens menores e exclusão de absorção de sumidouros de R4.H2. Nenhum grau quatro é necessário. Sejam j folhas-sumidouro escolhidas, 1≤j≤s≤min(n−2,2j+1), com ao menos s folhas-sumidouro no total. Cada pai escolhido tem pelo menos uma folha escolhida. Na versão terminal, todas as saídas de cada pai escolhido são para suas folhas escolhidas.

**Critério terminal.** Se 2n≤s+2j+8, há imersão. Os pesos dos pais podem ser arbitrários.

Retire as j folhas. Pelo lema few_global_scores_le_succ da R24269 há no máximo s−1 vértices de grau de saída ≤s+1. Restam pelo menos 2n−1−s≥2(n−j)−2 para imergir por indução o núcleo de c=n−j≥2 vértices. Denote sua imagem por C. Tente casar cada folha com uma saída livre da imagem do pai.

Se Hall falhar, complete o conjunto deficiente com todas as irmãs escolhidas. A vizinhança não muda. Obtemos q≥1 pais Q e w folhas com união de saídas fora de C de tamanho ≤w−1. Pelo menos u=n+j−1−w vértices fora de C dominam simultaneamente Q. Fixe U com esse tamanho. Um pai terminal tem um predecessor no núcleo conexo, logo usa no máximo c−2 saídas em C. Assim w≥s+j+5−n.

Para T contido em Q, escreva L(T) para o total de pais e respectivas folhas escolhidas em T. Queremos 2(n−L(T))−2≤u e L(T)≤s+3. A primeira condição vale para Q pois w+2q≥n−j−1. Tome T minimal por inclusão para ela. Se |T|≤3, a segunda é imediata. Se |T|≥4 e L≥s+4, retire o bloco mais leve. Restam pelo menos 3L/4≥n/2 unidades por 2n≤3s+8, suficientes pois u≥n−1. Contradição.

Preserve as imagens dos pais de T. Atribua suas folhas gulosamente. Antes da última atribuição há no máximo L−1 posições ocupadas, entre as quais o próprio pai, e o grau é ≥s+2. Nenhuma saída cai em U. Descarte o restante da antiga cópia e reimerja toda a floresta restante em U pelo lema de floresta induzida de R4. Para ordem zero ou um a escolha é direta. Cada aresta entre as partes aponta para um pai fixado, como exigido. Isso completa a imersão. Em particular, vale para qualquer árvore de H≥2 centros com cinco folhas por centro e cada ligação substituída por uma fonte apontando para ambas as extremidades, pois n=7H−1 e j=s=5H.

## 3. Permitir saídas internas

Para cada pai escolhido i, além das kᵢ folhas selecionadas, permita ramos privados de massa total fᵢ. Cada ramo é uma componente de D−i, vista sem orientações, ligada por uma saída de i e sem outro pai escolhido ou folha selecionada. Exija que os blocos sejam disjuntos, sem arcos entre si, e que todas as demais arestas da fronteira incidam para dentro no pai. Ponha

- Lᵢ=1+kᵢ+fᵢ e M=max Lᵢ.
- E=Σ max(0,kᵢ−2−2fᵢ), somando sobre todos os pais escolhidos.

**Critério com ramos privados.** Bastam 3n+E≤2s+3j+9 e ⌊n/2⌋+M≤s+4.

Repita a construção do núcleo, conservando os ramos privados. Sem descontar predecessor, Hall dá w≥s+j+4−n. Agora L(Q) soma os blocos inteiros. Temos 2L(Q)+E≥3w, portanto 2L(Q)−w≥2w−E≥n−j−1. Logo 2(n−L(Q))−2≤u. Acrescente blocos até cumprir essa condição. Antes do último, a soma era <⌊n/2⌋, pois u≥n−1. Assim L≤⌊n/2⌋−1+M≤s+3. Mantenha as imagens dos pais e dos ramos privados dos blocos selecionados. A mesma atribuição gulosa e a mesma reimersão em U funcionam. O isolamento dos ramos preserva todas as arestas de fronteira.

**Família mista.** Tome qualquer árvore de H≥5 centros e substitua cada ligação por uma fonte binária. Em H−B centros acrescente cinco folhas-sumidouro. Em B centros acrescente seis folhas-sumidouro e um caminho privado p→a←b de dois vértices novos. Então n=7H+3B−1, s=j=5H+B, E=3(H−B), M≤9. As duas desigualdades seguem de B≤H e H≥5. Para B=H nenhum pai de folha-sumidouro é terminal. Nem profundidade nem equilíbrio dos ramos entram na prova.

**Lacuna.** Com H≥5 centros, cinco folhas por centro e nove vértices internos por ligação orientada para as duas extremidades a partir de uma fonte central, n=15H−9 e s=j=5H. A contagem oficial n+4≤3j ainda vale, mas os dois critérios de densidade acima falham com todos os pais selecionados. Isso limita os critérios, sem afirmar uma falha de imersão ou a sobrevivência a todas as demais reduções. Próxima prioridade é usar o pivô de grau quatro para reimergir separadamente componentes da floresta residual quando 2(n−L)−2>u, comparando cada tamanho com a capacidade restante. Também falta tratar saídas internas compartilhadas por dois pais.

## Evidência e continuidade

- [Redução oficial R4](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.lean), [Hall finito em Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Combinatorics/Hall/Finite.lean), R24269 via OutsideRoom, [R24284](../R24284/README.md). Consulta pública inconclusiva quanto a uma solução externa. Sem reivindicação de prioridade.
- [check.mjs](check.mjs) produz JSONL com 480 perfis externos, 9.125 triplas de parâmetros terminais e 1.876 pares da família mista. Testes aritméticos, sem enumerar torneios. Os dois últimos grupos percorrem 34.096 e 338.531 subcasos, respectivamente. Chaves de reprodução por etapa (k,t), (n,j,s), (h,b).
- Planejamento Astra 6.3 Alto e execução Sol 6.2 Alto, reutilizados sem escalada. Planejamento em sete etapas, na ordem de parametrizar braços, reservar centros, contar candidatos, testar a folga, identificar o primeiro déficit, substituir por Hall e estender aos ramos privados. A coordenação desenvolveu a troca por Hall, a extensão privada e as verificações. O planejador auditou a troca terminal e refinou a densidade. O executor preparou a parametrização e as contas de reimersão, adaptadas aqui. Três hipóteses principais, duas provas escritas condicionais, zero novos lemas compilados.
- Quadro P01–P07 concluído no escopo inicial. P06 ganha critérios de reimersão e P07 um limite de densidade. Frentes 1 e 2 parciais. Sem nota ou submissão no Left to Solve. Registros SQLite, mapa e planilha ainda precisam ser conciliados após restabelecer o ambiente.
