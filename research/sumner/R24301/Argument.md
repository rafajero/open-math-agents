# R24301 · Substituição de um trecho terminal

**Lema auxiliar, prova informal sob indução.** Seja T uma árvore orientada de ordem n em que há um trecho y→x→t. Os únicos vizinhos de x são y e t. Além de x, os únicos vizinhos de t são p folhas-fonte e q folhas-sumidouro, p≥q≥1. Suponha a conjectura de Sumner nas ordens menores que n. Então T se imerge em todo torneio de ordem 2n−2. Não se exige que o resto da árvore seja dirigido nem que o torneio tenha um pivô. Inverter simultaneamente todos os arcos dá a versão dual.

## Muitas folhas-fonte

Escreva m=n−p−q−1 para a ordem da árvore restante depois de retirar t e suas folhas. Se m≤p+2, escolha para t o vértice com exatamente 2q sucessores na lista de uma ordem mediana do torneio. Aqui sucessores na lista são as posições posteriores, sem restrição nos arcos. Há 2n−3−2q posições anteriores. Movendo esse vértice para o fim ou para o início vê-se que ele vence pelo menos q vértices posteriores e recebe arcos de pelo menos n−q−1=m+p vértices anteriores. Com efeito, a ordem maximiza o número de arcos para a direita e a mudança não pode aumentá-lo.

Como m≥2 e 2m−2≤m+p, a indução imerge o restante entre essas entradas. Obtém-se automaticamente x→t. Sobram p entradas para as folhas-fonte e há q saídas para as folhas-sumidouro. Esta parte só exige que todas as ligações do restante com t apontem para t. Se o restante for uma floresta, basta completar a uma árvore orientada por arcos arbitrários entre componentes. Para m=1 a imersão do restante é imediata.

## Um arco a partir dos lugares reservados

Se m>p+2, substitua em T o ramo de x inteiro por p+q+1 novas folhas-sumidouro ligadas diretamente a y. Saem p+q+2 vértices. A nova árvore tem ordem n−1 e a indução a imerge em qualquer conjunto de 2n−4 posições do torneio. Retire só as imagens das folhas novas, preservando a cópia do resto. Agora há um conjunto F de

    (2n−2) − (n−1−(p+q+1)) = n+p+q

lugares livres. Nele, o conjunto W das imagens retiradas tem p+q+1 lugares vencidos pela imagem de y.

No torneio induzido em F, seja B o conjunto dos vértices com pelo menos p+1 entradas e pelo menos q saídas. Há no máximo 2p+1 vértices com entrada no máximo p, pois a média das entradas no subtorneio dos próprios vértices é metade de sua ordem menos meio. Analogamente, há no máximo 2q−1 com saída menor que q. Assim

    |B| ≥ n+p+q − (2p+1) − (2q−1) = n−p−q = m+1 > p.

Existe um arco de W para B. Caso contrário W∩B tem no máximo um elemento, pois entre dois elementos distintos há um arco. Todo elemento de W fora de B recebe arcos de B inteiro, logo já tem pelo menos p+1 entradas. Como não pertence a B, tem menos de q saídas. Seguiria

    p+q+1 = |W| ≤ 1+(2q−1) = 2q,

contrariando p≥q. Use a origem do arco para x, o destino para t e escolha as folhas entre as entradas e saídas do destino em F. Mesmo descontando x, há pelo menos p entradas. Os dois conjuntos de folhas são disjuntos e a ligação y→x está garantida.

## Consequência para os braços de R24300

Sob a mesma indução, qualquer braço de comprimento d≥2 e cargas p≥q≥1 resolve a árvore toda, quaisquer que sejam os demais braços. Por exemplo, os perfis com dois braços (7,12,2) e três (1,1,7) agora estão cobertos. Para d=1, o vértice anterior a t pode ter vários outros vizinhos e não se justifica substituir x. Para p<q, a desigualdade final por si só não gera a contradição.
