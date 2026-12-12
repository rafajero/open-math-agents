# R24296 · Ligações arbitrárias entre centros na Frente 1

**Teoremas formais.** [Merge.lean](Merge.lean), SumnerLowDegree.Front.all_lengths, e [Dual.lean](Dual.lean), all_lengths_source, concluem Embeds D G. Sob a indução de Sumner para ordens menores, n ≥ 7, ausência do coração de quatro vértices de [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2), torneio de ordem 2n−2 e algum vértice de grau de entrada ou de saída ≤ 4, basta que

* todas as folhas sejam sumidouros e todo vértice de grau não orientado ≥ 3 tenha uma folha vizinha, ou
* todas as folhas sejam fontes e todo vértice de grau não orientado ≥ 3 tenha uma folha vizinha.

Isto inclui simultaneamente adjacências, ligações de duas arestas e ligações maiores, em orientações arbitrárias e sem limite no número de centros. Os itens 1 e 2 ficam fechados no escopo de centros com folhas próprias de um único sentido. O enunciado principal e a Frente 1 geral seguem abertos. Em particular, não se pode apagar a condição das ramificações ao interpretar o resultado.

## Por que funciona

No caso de folhas-sumidouro, se um vértice do torneio tem entrada ≤ 4, a existência de uma fonte interna na árvore resolve pela R24220. Para saída ≤ 4, a exclusão do coração de quatro implica duas fontes distintas. A conexão entre elas força um vértice r com duas entradas. Se for sumidouro interno, a R24220 resolve. Caso contrário, r tem grau pelo menos três e por hipótese tem sua própria folha.

[Branch.lean](Branch.lean) usa pontes e componentes conexas de Mathlib para obter duas partes disjuntas nas entradas de r, cada qual contendo uma folha original. Selecione essas duas folhas e a de r. Após a poda, imerja o restante nos predecessores do pivô. A [R24295](../R24295/TripleReserve.lean) implica que, se a árvore falhasse, todo predecessor livre do pivô venceria todas as imagens dos pais selecionados. A parte menor, sem a folha que perdeu, tem tamanho m com 2m+2 ≤ n. A indução a imerge nos pelo menos n−4 predecessores livres. O arco cortado continua correto. A nova imagem do pai nessa parte vence a antiga. Reaplicando a mesma rigidez à nova cópia, a antiga vence a nova, impossível.

A prova em [Cut.lean](Cut.lean) vale para qualquer parte cuja fronteira saia para os pais selecionados. O lema merge_cut em Merge.lean também se aplica com folhas mistas se as duas partes nas entradas de r e o próprio r tiverem as três folhas-sumidouro necessárias. [Wide.lean](Wide.lean) amplia a reserva para n−1, sob a condição de que os pais selecionados na parte movida contribuam uma única folha selecionada cada. [Argument.md](Argument.md) apresenta ampliações por escrito, incluindo uma condição quantitativa para folhas mistas. Para a orientação de saída quatro ela é h ≥ 2(Mₖ+s)−1 com h ≥ 2, usando a notação desse arquivo. A prova Lean de all_lengths é independente dessas ampliações e do resultado externo de Dross e Havet.

## Compatibilidade dos testes anteriores

[Eleven.lean](Eleven.lean) formaliza a exigência de onze posições de largura um quando há três pais distintos. [check.py](check.py) constrói um torneio de 36 vértices com saída mínima quatro, entrada mínima ≥ 9, forte conexidade após qualquer exclusão, onze posições de largura um e dezenove posições de largura quatro com saída ≥ 25. Cada um dos 4.495 trios de predecessores do pivô tem predecessor comum entre as dezenove. Além disso cada predecessor do pivô vence uma classe completa de tamanho três. A combinação dessas condições específicas é compatível. Não se testaram todas as hipóteses de R4.H2 e não se afirma falha de imersão.

## Auditoria

Lean 4.33.1 e Mathlib 0df444a, seis fontes com 14 declarações auditadas por #print axioms, somente propext, Classical.choice, Quot.sound. Os arquivos .log contêm os resultados. Reutilizar R24295 e a infraestrutura de compilação da R24277. Compilar Cut, Branch, Merge e Dual nessa ordem. Wide e Eleven podem ser compilados após as dependências anteriores à rodada. A consulta de 14h36 UTC de 12/12/2026 manteve abertos o principal e R4.H2. Planejamento, ampliações e estudo estrutural por Astra 6.3 Alto. Eleven por Sol 6.2 Alto. Corte, composição formal, teste e auditoria pela coordenação.
