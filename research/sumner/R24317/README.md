# Sumner R24317 · Fixar a raiz do ramo maior

12/12/2026 · Passos indutivos formalizados sob a hipótese de [R4](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2). D é uma árvore orientada de ordem n e G um torneio arbitrário de ordem 2n−2. Supõe-se Sumner para todas as ordens menores. As conclusões abaixo excluem configurações de um contraexemplo de ordem mínima global. A conjectura geral continua em aberto nesta abordagem.

## Um ramo de entrada e dois de saída

Em [Mixed6.lean](Mixed6.lean), Pin.mixed6 e Pin.mixed6Dual concluem Embeds D G. Vale para a partição explícita [Mixed.Layout](../R24312/Parts.lean), com orientações internas arbitrárias, um ramo de entrada de tamanho a e dois de saída de tamanhos b,c, ou todos os sentidos invertidos. Basta

**2 ≤ a ≤ b+c e 1 ≤ c ≤ b ≤ 2c+6.**

O caso b≤2c+5 vem de [R24316](../R24316/Universal.lean). A fronteira b=2c+6 é nova em relação a esse critério. Não há condição de semigrau nem limite superior de ordem.

### O grau crítico

Escreva v para o vértice de B que recebe o arco do centro o. Para uma posição p do torneio, sejam O seus sucessores e I seus predecessores. [Pin.threshold](Pin.lean) trata |O|=2b−3 sempre que b≥2c+3, sem a restrição a≤b+c. Nesse caso |I|=2a+2c+2. Para cada z em I aplique a indução a B em O∪{z}.

* Se alguma cópia tem raiz em O, coloque o centro em p. Reserve I sem z para A e use os pontos de O fora da cópia para C. Sobram pelo menos b−3 pontos em O, suficientes para C.
* Caso contrário a imagem de v é necessariamente z. Encaixe primeiro a floresta induzida em A∪C∪{o,v}, de ordem a+c+2, em I. Escolha z como a imagem de v. A cópia de B em O∪{z} se junta à primeira exatamente em z. A posição do centro agora vem da primeira cópia.

A segunda alternativa usa o fato de podermos escolher z depois de encaixar o restante. A indução sobre florestas é o lema oficial de R4. Não se pressupõe um teorema com raiz prescrita.

### Os demais graus

Para b=2c+6 ponha d=b+c e t=2b−2. Se o grau de saída é menor que t e diferente do valor crítico, é no máximo 2b−4. A conta antiga para recolocar A volta a funcionar. [Chain6](Chain6.lean) conecta o caso local a até sete escolhas de pivô. Nas três primeiras usamos 2d posições. Nos passos seguintes usamos as quantidades abaixo.

| Parâmetro | Posições | Justificativa |
|---|---:|---|
| d=9 | 17 | [Short](Short.lean), um ramo de um vértice |
| 12≤d≤22 | 2d−2 | Uma retirada ou arborescência |
| 23≤d≤50 | 2d−3 | Duas retiradas, arborescência ou estrela maior |
| 51≤d≤110 | 2d−4 | [Tight](Tight.lean) desconta a própria raiz dos candidatos a predecessor |
| d≥111 | ⌊(238d−259)/120⌋ | [Reserve](Reserve.lean) e Directed.directedSource de R24314 com 17 candidatos |

[Trim](Trim.lean) e [EdgeStep](EdgeStep.lean) ajustam a reserva. Entre os subconjuntos dos pivôs anteriores escolha um I mínimo em cardinalidade com h+i≤2d+1, onde i=|I| e h conta os sucessores comuns de I e do novo pivô p. Se 2t+i>h+2d+1 no caso relevante, há pelo menos dois pivôs em I. Retirar qualquer um libera pelo menos 2d+3−i−h novos sucessores de p. Esses ganhos são disjuntos. Logo p tem pelo menos a+t sucessores e pode perder a posições para A sem prejudicar a escolha. Basta proteger a reserva dos pivôs antigos. Isso evita impor a condição uniforme b≤3c nos tamanhos pequenos.

## Centro misto de grau arbitrário

[CenterPlus](CenterPlus.lean) usa as duas partições Branches.Plan, de saída e de entrada, e os limites hereditários HasSmallPieces de [R24312](../R24312/MixedCenter.lean). Sejam e,b os tamanhos dos maiores ramos de entrada e saída, f,c as somas dos demais ramos de cada lado. Com e,b≥2, Branches.balancedPlus prova Embeds D G se

**b ≤ f+2c+6 e e ≤ c+2f+6.**

Branches.mixedPlus inclui também tamanhos unitários, com as condições exatas (e−2)₊+b≤e+f+2c+4 e (b−2)₊+e≤b+c+2f+4. É uma via alternativa ao resultado de grau três. Por exemplo, e=b=10, f=c=2 satisfaz o novo critério e falha no anterior max(e,b)≤f+c+5.

[SidePlus](SidePlus.lean) mantém o ramo B ao recolocar as entradas. Se faltar espaço, há pelo menos b+2c+1 sucessores. Com pelo menos 2b−2, basta refazer B inteiro nesses sucessores. No limite 2b−3, duas ligações de o para B já liberariam outra posição. Resta uma ligação única, o que permite aplicar [PinForest](PinForest.lean). O argumento dual trata a outra classe de posições. A passagem de uma árvore concreta às partições exigidas continua explícita nas hipóteses formais.

## Verificação e limites

Lean 4.33.1 e Mathlib v4.33.1. Incluir no LEAN_PATH os módulos anteriores, em especial Universal de R24316 e MixedCenter de R24312 com suas dependências. Executar `bash recheck.sh`. As [16 auditorias](axioms.txt) dos 11 módulos usam apenas propext, Classical.choice e Quot.sound no conjunto. A prova não depende dos testes numéricos.

`python3 check.py > tests.csv` reproduz 9.041 verificações. Nos 4.845 perfis ordenados e,b≥2, f,c≥0 e n≤21, o critério de grau arbitrário passa de 3.774 para 4.207, com 433 perfis adicionais. Cada perfil agrega muitas árvores e a comparação se restringe aos dois critérios de grau arbitrário. Também foram verificadas 4.096 cadeias com a=b+c e 100 perdas de uma unidade na tentativa de avançar a b=2c+7. Essas perdas e os 638 perfis fora do critério não são contraexemplos.

Próxima lacuna. Em b=2c+7 e grau de saída 2b−4, a indução para B requer dois pontos adicionais. A raiz pode cair em qualquer um deles. A prova atual fixa um só. Uma direção é obter dois sucessores livres do centro na cópia complementar ou controlar em qual dos dois pontos a raiz pode cair.

Consultados R4, R24312–16, Mathlib local, quadros principal, R4.H2 e R4.H2.R2.H2 (30, 30 e 1 notas visíveis), o registro público da conjectura e o resumo de [Ai e Lian](https://arxiv.org/abs/2608.11667). Cobertura parcial. Nenhum relato externo é tomado como premissa.
