# R105 · Quatro sumidouros no corte 24

Nas 50 classes da R102 com sete pais e corte 24, fica provado o caso de R4.H2 com duas folhas sumidouras e dois sumidouros internos, sob a hipótese indutiva do enunciado. O resultado dual segue por reversão simultânea. A conjectura de Sumner e o alvo público R4.H2 continuam em aberto.

**Teorema auxiliar.** Seja T uma árvore orientada de ordem pelo menos oito com exatamente quatro sumidouros, dois deles folhas. Então T contém um conjunto terminal de sete vértices que admite uma imersão em Paley7, ou contém um vértice que aponta para os quatro sumidouros. Na segunda alternativa T possui o coração de quatro vértices excluído pelo enunciado de R4.H2. “Terminal” significa que todo arco com origem no conjunto tem também seu destino nele. A imersão é injetiva e preserva arcos.

## 1. Obstrução e censo

A extensão incondicional do lema da R104 falha. Na menor ordem da faixa solicitada, 10, considere os arcos 0→1, 0→2, 0→3, 0→4, 5→0, 6→1, 7→2, 8→5, 9→8. Os sumidouros 1 e 2 são internos e os sumidouros 3 e 4 são folhas. Há cinco não folhas. Um conjunto terminal que omite 0 deve omitir também 5, 8 e 9, e assim tem no máximo seis vértices. Se inclui 0, precisa incluir as quatro saídas dele. Paley7 tem grau de saída três em cada vértice. Logo nenhum conjunto terminal de sete se imerge nele.

| Ordem | Árvores sem bloco, com o perfil indicado e pelo menos cinco não folhas, a menos de isomorfismo |
|---:|---:|
| 10 | 1 |
| 11 | 5 |
| 12 | 15 |
| 13 | 42 |
| 14 | 108 |

O censo por remoção de fontes reaproveita as florestas de ordem sete da R103 e a classificação da R104. Remover uma fonte preserva qualquer bloco que a omita. Se há um bloco próprio, seu complemento contém uma fonte da floresta original. Por isso acima da ordem sete é exato exigir que todas as remoções de fonte falhem para classificar uma floresta como obstrução. A auditoria em C++ procura diretamente os subconjuntos terminais e suas imersões. Com as extensões e os testes de reposição incluídos, examinou 39.479 entradas e 1.382.806 subconjuntos terminais.

## 2. Poda para a ordem 14

Para uma floresta orientada de ordem pelo menos dez, com até quatro sumidouros e pelo menos cinco vértices de grau não orientado ≥2, o lema small_kernel produz uma subfloresta terminal de ordem 10 a 14 com as mesmas duas desigualdades. Uma fonte tem no máximo quatro saídas, pois seus ramos alcançam sumidouros distintos. Com dez ou mais não folhas, a remoção de uma fonte pode custar no máximo cinco. Com seis a nove, acima da ordem 14 há uma folha fonte fora da união dos não folhas e dos sumidouros. Com exatamente cinco, protege-se um conjunto de tamanho no máximo 2·5+4, pelo argumento de vizinhos da R104. O restante da prova usa outra redução, que conserva a identidade dos quatro sumidouros e admite uma classificação menor.

## 3. Prova da dicotomia em qualquer ordem

Comece pelos quatro sumidouros, um conjunto terminal. Até obter oito vértices, adicione um sumidouro do complemento atual. Toda subfloresta orientada finita não vazia é acíclica e tem tal vértice. O conjunto aumentado continua terminal. O novo vértice tem pelo menos uma saída para o conjunto anterior, pois todos os sumidouros originais já estão presentes. Suas saídas atingem componentes distintas da floresta anterior, pois dois destinos na mesma componente produziriam um ciclo não orientado. Estas são precisamente as extensões verificadas. Um bloco encontrado em qualquer etapa continua terminal na árvore inteira.

A verificação parte de quatro vértices isolados. Em cada extensão o certificado dá uma imersão de sete vértices fechados pelas saídas em Paley7 ou uma permutação identificando a próxima floresta com um representante. As tabelas consecutivas são comparadas inclusive na rotulação. Entre 543 extensões, 377 recebem blocos explícitos. No nível de oito vértices há 19 representantes restantes e todos são conexos. Nove têm um vértice apontando para os quatro sumidouros. Nos outros dez, marque em cada representante os dois sumidouros internos da árvore original. A marcação deve incluir todo sumidouro que já tem ao menos dois vizinhos no representante. Ao todo, existem 51 marcações compatíveis.

Seja A um desses representantes conexos, visto dentro de T. Todos os sumidouros estão em A e todas as saídas dos vértices de A terminam em A. A floresta conexa A tem |A|−1 arcos. Sobram exatamente |T|−|A| arcos com origem fora de A. Cada vértice fora de A tem saída positiva, logo tem exatamente uma saída. Para cada sumidouro marcado de grau atual um escolha um predecessor que lhe falta em A. Dois sumidouros distintos exigem predecessores distintos, e cada predecessor acrescentado aponta apenas para o respectivo sumidouro. O conjunto aumentado é terminal e suas linhas de adjacência são exatamente as usadas no teste. Em cada uma das 51 marcações o certificado exibe um bloco que se imerge em Paley7. Isso prova a dicotomia para qualquer ordem.

Na alternativa radial, denote por c o centro. Os graus de saída positivos em excesso de um somam (n−1)−(n−4)=3. As quatro saídas de c já consomem esse excesso. Assim todo outro não sumidouro tem uma saída. Tome como coração ordenado c, os dois sumidouros internos e uma folha sumidoura. Cada um dos três últimos é adjacente ao primeiro. Tome como conjunto auxiliar a outra folha sumidoura, que recebe um único arco, de c. Cada vértice residual tem uma saída, e a folha auxiliar não é adjacente a nenhum deles. Essas verificações dão todos os quantificadores do coração na redução pública. Portanto sua exclusão força o bloco. Na árvore de ordem dez acima, o coração é (0,1,2,3) e o conjunto auxiliar é {4}.

Nas 50 classes da R102 o alvo do bloco são os sete pais P, que induzem Paley7. O conjunto Q tem tamanho 2(n−7)−2 e aponta para P. A floresta complementar tem n−7 vértices e a hipótese indutiva de R4 a embute em Q após estendê-la a uma árvore na mesma ordem. A colagem da R103 fornece a imersão de T. Isso cobre todas as distribuições possíveis do excesso três de saída.

## 4. Validação e continuação

Lean 4.8 verificou a poda, a construção de um conjunto terminal de tamanho prescrito, a restauração, a conta de graus, a construção do coração com o predicado oficial, o exemplo de ordem dez, todos os certificados finitos e a colagem condicional. A identificação entre a representação por listas e as árvores arbitrárias do alvo, a contagem dos arcos de uma subárvore e a obtenção das hipóteses da colagem a partir do corte estão justificadas na prova escrita. A dicotomia e sua aplicação são provas assistidas por computador. Ainda não há um único teorema Lean que derive esta conclusão diretamente das hipóteses oficiais. verification.log apresenta as dependências de axiomas de cada declaração.

Para reproduzir, use Python 3, C++17, o executável Lean 4.8 do projeto e LEAN_PATH com Mathlib e Sumner_TwoLeafPools da R45. Execute bash verify105.sh. O script gera os certificados em um diretório temporário e usa as fontes das pastas irmãs 103 e 104.

**Próximo passo.** No mesmo corte, estudar cinco sumidouros, dos quais dois são folhas. Começar com os cinco sumidouros e localizar a primeira obstrução que persiste após restaurar predecessores. Quando um centro aponta para os cinco, testar o coração formado pelo centro e os três internos, com as duas folhas no conjunto auxiliar. O caso com seis sumidouros, os cortes maiores e os conjuntos maiores de pais permanecem no planejamento.

Fontes consultadas incluem o predicado público de R4.H2, o quadro do problema, os certificados anteriores e os lemas locais de Mathlib sobre conjuntos e cardinalidades. [Redução pública R4](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.lean) · [R102](https://github.com/rafajero/sumner-lean/commit/3fda8fe808f5c7e653523ea3c9c418b5e9125ee8) · [R103](https://github.com/rafajero/open-math-agents/commit/008b31406f43efab786e207821bdfdce8f7b926f) · [R104](https://github.com/rafajero/open-math-agents/commit/48401632c479730b1fc908c05e0f1c10a6ff4290)
