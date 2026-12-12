# Sumner R24304 · Bifurcações com filhos de cargas distintas

**Prova escrita auxiliar.** Alvo original preservado. Cada torneio de ordem 2n−2 deve conter toda árvore orientada de ordem n≥2. Fechamos a família 6m+1 de [R24303](../R24303/README.md) e uma classe mais ampla, sem hipótese de grau ou de indução. A Frente 1 geral de R4.H2 permanece aberta.

## Enunciado

De o saem b≥1 caminhos disjuntos fora da raiz, de comprimentos dᵢ≥1, até uᵢ. Cada uᵢ tem hᵢ≥0 folhas-sumidouro e tᵢ≥1 filhos internos vᵢⱼ. Em cada vᵢⱼ ponha pᵢⱼ≥1 folhas-fonte e qᵢⱼ≥1 folhas-sumidouro. Acrescente r≥0 peças laterais disjuntas, cada uma com três vértices novos e arcos x→z→o, z→y. Escreva

    Pᵢ = Σⱼ pᵢⱼ,   Qᵢ = hᵢ + Σⱼ qᵢⱼ,   Dᵢ = dᵢ+tᵢ,
    n = 1 + 3r + Σᵢ (Dᵢ + Pᵢ + Qᵢ).

A árvore se imerge em qualquer torneio de ordem 2n−2 quando cada uma das três listas Dᵢ, Pᵢ, Qᵢ é constante. A distribuição das cargas pode variar. Também basta qualquer uma destas condições alternativas, mesmo com totais distintos.

1. Qᵢ ≤ 2Pᵢ em todos os ramos.
2. Σ max(0,Dᵢ−2Qᵢ) ≤ δ, com δ=r+1 se r>0 e δ=0 se r=0.
3. 2Σ(Pᵢ−tᵢ) ≤ Σ Dᵢ.

De fato, com totais constantes D,P,Q, se as duas primeiras falham então D>2Q>4P e vale a terceira. O dual é imediato pela reversão de todos os arcos.

**Aplicação.** Em R24303, r=2, t=2, p=2m e q=m por filho. Com h=6m+1, temos P=4m e Q=8m+1. Para d≤16m vale a reserva e para d>16m vale a expansão. Isto cobre todos os b≥3, d,m≥1. Na verdade, qualquer h comum serve.

## 1. Ordenar irmãos e usar Hall no prefixo

Use a construção de R24303. J resulta da retirada das folhas-fonte. O núcleo de entrada contém o e os r vértices z. Há c=1+r+ΣDᵢ internos em J e a=c pais de saída, k=max(1,r) pontas de entrada. Não há custo adicional para os pedidos de folhas-fonte. No guloso de saída coloque os filhos internos de uᵢ antes das folhas de uᵢ. Entre os internos, ponha os com q≤2p primeiro. Todo prefixo de irmãos satisfaz Σq≤2Σp, pois ou contém só filhos com q≤2p ou o complemento tem q>2p por filho e o total satisfaz a desigualdade. Só depois do último irmão pode entrar na conta hᵢ, e o total ainda cabe.

Para cada pai de entrada x na cópia, tome S dos internos estritamente anteriores. A prova de Hall de R24303 só precisa dos prefixos realizados. Cada ramo paga suas folhas anteriores com o dobro dos pedidos em S nesse ramo. Se x é um dos z, S só contém outros z, que pagam suas próprias folhas. A carga total com os internos é no máximo 2|S|, e a cota disponível é c−k+1+2|S|. Se x é terminal, todos os r vértices z já estão em S porque seus arcos apontam para o. Cada um economiza uma unidade, assim |S|−r≤c−k+1. Hall conclui.

## 2. Reservar as saídas e inserir as peças laterais no sentido inverso

O núcleo C contém apenas o, os caminhos e os filhos internos vᵢⱼ. Assim c=1+ΣDᵢ, T=Σtᵢ pontas, P=3r+ΣPᵢ, Q=ΣQᵢ. Na ordem mediana use

    L=2P+c−T−δ−1,    M=c+T−1,    R=2Q+δ.

L é não negativo, pois P≥T+3r e c≥T+1. No meio, o guloso do [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167) coloca C com cada arco crescente. Para um pai de saída x, conte e pedidos cujos pais estão depois dele e t imagens de C depois dele. Cada ramo com uᵢ posterior contribui no máximo Dᵢ imagens e todos os Qᵢ pedidos. Nos outros ramos, só os filhos vᵢⱼ podem estar depois de x, cada qual com ao menos um pedido. Logo t≤2e+δ. Reserve os pedidos de saída por [R24299](../R24299/Reserva.md).

No torneio inverso cada peça lateral tem o→z, z→x, y→z. Substitua-a por o→z, o→y, z→x. Quando o terminar de reservar os pares, dê o nome z ao perdedor de cada par e y ao vencedor. Ambos perdem para o, logo a ligação e y→z estão asseguradas. Só depois processe z. O conjunto das vagas consumidas pelo pai independe da atribuição. Se faltar uma posição durante a reserva, qualquer atribuição parcial compatível com a árvore auxiliar reproduz essa falha. Nenhum filho foi processado ainda.

Há T+δ pais ativos no sentido inverso, incluindo o e todos os z se r>0. A reserva lida apenas com as vagas, portanto a troca de nomes não altera os bloqueios. Se u vagas centrais forem gastas e B ficarem indispensáveis, a família apertada de R24299 dá B≤u. Uma falha implicaria L+(T+δ)+2+u≤2P+c+B, impossível pela definição de L. Restaure as peças e complete o casamento.

## 3. Expandir junto à raiz

Aplique [R24302](../R24302/README.md) com núcleo unitário o. No lado de saída a₊=1+ΣDᵢ e E₊=Σ(Pᵢ−tᵢ), porque cada vᵢⱼ com suas pᵢⱼ fontes custa pᵢⱼ−1 posições adicionais. Na entrada a₋=δ, E₋=0 pela substituição anterior. A hipótese dá 1+2E₊≤a₊+a₋. A igualdade é permitida pois M−1=0 é par.

## Auditoria e limite

[Forks.lean](Forks.lean) importa Lock e Suffix. Oito lemas auxiliares verificados em Lean 4.33.1 por #print axioms em Forks.log, sem sorryAx ou axiomas de projeto. A composição de imersão é escrita. [check.py](check.py) reproduz 6.144 testes aritméticos, sem enumerar torneios. Entre os 3.840 casos 6m+1 há 1.728 reservas e 2.112 expansões. Nos demais há 1.200 prefixos, 836 reservas e 268 expansões. Consultados Mathlib, reduções locais, R24298–R24303, principal e R4.H2 no Left to Solve.

Uma tentativa de manter z e o no centro sem as folhas y contava z indevidamente como pai de saída no núcleo. Mover as peças inteiras para a entrada corrige a largura.

**Lacuna.** Tome r=2 e três ramos de t=2. Em dois use d=1,h=0 e (p,q)=(10,1) em cada filho. No terceiro use d=30,h=4 e (p,q)=(1,1). O último tem Q=6>4, excesso de sufixo 32−12=20>3, e a expansão pede 72≤38. Os três testes falham. Isto não exclui outros critérios. Prioridade para combinar a reserva dos ramos curtos com a expansão do longo sem ocupar duas vezes as vagas do bloco.
