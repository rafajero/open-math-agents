# R24300 · Braços de comprimentos e multiplicidades variáveis

**Provas informais auxiliares.** Seja o uma raiz com k≥1 braços dirigidos para fora de comprimentos dᵢ≥1. A ponta do braço i recebe pᵢ≥1 folhas-fonte e aponta para qᵢ≥1 folhas-sumidouro. Escreva D, P, Q para as somas e n=1+D+P+Q. O alvo aqui é imergir essa árvore em qualquer torneio de ordem 2n−2. As provas dispensam indução e a hipótese de semigrau da Frente 1. Para inverter todos os arcos aplique o resultado ao torneio oposto. O caso misto de R4.H2 em geral permanece aberto.

## Primeiro todas as saídas

Se qᵢ≤2pᵢ para todo i, a imersão existe. Ponha c=1+D. Depois das primeiras L=2P+c−1 posições de uma ordem mediana sobram c+2Q−1 posições. O [Teorema 12 de Dross e Havet](https://arxiv.org/pdf/1812.05167) coloca ali a arborescência de saída completa com c+Q vértices e Q pontas, cada filho depois de seu pai. Para uma família não vazia de pedidos de folhas-fonte, tome o primeiro pai representado e o conjunto S de pontas de braços estritamente anteriores. Antes dele há no máximo c−1+Σ_{i∈S}qᵢ posições ocupadas. As L posições iniciais estão livres. Pela propriedade mediana, pelo menos metade das posições anteriores vence o pai. Após descontar as ocupadas, restam pelo menos

    (L−(c−1)−Σ_{i∈S}qᵢ)/2 ≥ P−Σ_{i∈S}pᵢ

opções. A família pede no máximo essa última quantidade. Hall conclui. Mais geralmente, é suficiente que todo prefixo estrito de pontas na cópia obtida tenha soma de qᵢ−2pᵢ não positiva. Se a soma for positiva, ainda se pode descontar da soma o número de vértices dos caminhos estritamente depois do pai escolhido e o número de vagas livres no bloco antes desse pai. A paridade permite mais uma unidade nessa última comparação, pois o número de opções é inteiro.

## Três critérios e o caso uniforme

Aplique uma das alternativas abaixo.

1. Todos os qᵢ≤2pᵢ. Vale a prova anterior.
2. Todos os dᵢ≤2qᵢ. Vale [R24299, Reserva](../R24299/Reserva.md) com δ=0, pois cada braço posterior contribui no máximo seu comprimento e há k pais de folhas-fonte.
3. D≥2Σᵢ(pᵢ−1). Vale [R24298, Argument](../R24298/Argument.md) na raiz o, com arborescência de entrada trivial, a=1+D e E=Σᵢ(pᵢ−1).

Se os braços têm o mesmo triplo (d,p,q), isto esgota os casos. De fato, se q>2p e d>2q, então d>2(p−1). Nem o número k de braços nem os comprimentos precisam ser limitados. O exemplo de 336 vértices tem k=5, d=p=30 e q=7 e cai no primeiro caso. A prova anterior também permite comprimentos arbitrários se p e q forem fixos com q≤2p.

## Reserva de entradas em parte dos braços

Divida os braços em conjuntos não vazios A,B. Use os índices A,B em D,P,Q para restringir as somas. Escreva r=|A| e E_B=Σ_{i∈B}(pᵢ−1). É suficiente que

    D_B−2E_B ≥ D_A−r.

O procedimento preserva Hall apenas nas pontas de A. Coloque na ordem mediana um bloco de tamanho M=c+r−1, com c=1+D_A e L=2P_A+c−r posições à esquerda. À direita sobram R=2(D_B+P_B+Q_B+Q_A)−1 posições. No bloco coloque por Dross e Havet o núcleo de ordem c formado pela raiz e pelos caminhos de A. Para um pai de entrada x sejam t as posições do núcleo antes dele e e as folhas-fonte de A de pais anteriores. Se x é a j-ésima ponta na ordem da cópia,

    t ≤ c−1−(r−j) = c−r+j−1 ≤ c−r+2e.

Logo o argumento de [Reserva](../R24299/Reserva.md), invertendo ordem e arcos, garante Hall para as entradas de A e permite o guloso de saída com b≤u, onde b são as vagas centrais bloqueadas pelo casamento e u as já utilizadas pela saída. Em particular δ=c−r é não negativo.

O lado de saída contém as folhas-sumidouro de A e os braços completos de B. Para cada i em B trate a ponta e suas pᵢ folhas-fonte como uma componente de entrada, segundo a expansão de [R24298](../R24298/Argument.md). Seu pai imediato reserva 2pᵢ posições posteriores vencidas para esse grupo. Elas permitem imergir a estrela de entrada de pᵢ+1 vértices, pois no torneio induzido alguma posição recebe pelo menos pᵢ arcos. Atribua as sobras a pᵢ−1 vértices fictícios. Fixe a posição da ponta antes de processar os filhos desse grupo. A saída ampliada tem

    U = D_B+P_B+Q_B+Q_A+E_B

vértices externos e a=r+1+D_B pais ativos. São as pontas de A, a raiz e todos os vértices de caminho de B. Se em algum grupo não houver posições suficientes, complete arbitrariamente a atribuição parcial do grupo e prossiga na árvore ampliada para obter uma execução falha. A contagem de janelas de [R24299](../R24299/Argument.md) dá, se houver falha,

    R ≤ 2U+c−a−2+b−u ≤ 2U+c−a−2.

Mas a hipótese dá R≥2U+c−a−1. Portanto a saída se completa. Desfaça as expansões e use o casamento preservado. Para testar esse critério basta colocar em B os índices com dᵢ−2(pᵢ−1)>−(dᵢ−1), se os dois conjuntos ficarem não vazios, pois assim se maximiza a diferença entre os dois lados. Em caso de empate pode-se escolher qualquer lado.

Exemplo com triplos (d,p,q) dados por (3,12,1) e (5,1,4). Separadamente os três testes simples falham, pois 4>2, 3>2 e 8<22. Com A contendo o primeiro braço e B o segundo, a desigualdade é 5≥2. Repetir o par qualquer número de vezes preserva os cálculos.

## Cuidado com a escolha do bloco

Uma tentativa foi medir, *após* a imersão dos caminhos, a posição zᵢ da i-ésima ponta entre os c vértices da cópia. Para as entradas e saídas, respectivamente, aparecem os máximos de zᵢ−1−2Σ_{j<i}pⱼ e c−zᵢ−2Σ_{j>i}qⱼ. Uma cota na soma desses máximos não justifica por si só redistribuir a largura entre os exteriores. Mudar o início do bloco pode mudar a cópia e ambos os máximos. Seria preciso garantir cotas separadas antes de escolher o bloco, ou demonstrar uma interpolação entre cópias. As provas acima fixam todos os blocos antes de obter suas cópias.

## Grupos por comprimento

Agrupe os braços em classes G de mesmo comprimento d_G. Ponha P_G=Σ_{i∈G}pᵢ e Q_G=Σ_{i∈G}qᵢ. Em cada uma das duas primeiras alternativas acima basta a respectiva condição por grupos.

* Se Q_G≤2P_G para toda classe, use a construção com todas as saídas. Dentro de cada classe distribua os pares (pᵢ,qᵢ) em ordem crescente de qᵢ−2pᵢ. Cada segmento inicial dessa lista tem soma não positiva, pois sua média não supera a média da classe. Antes de cada ponta a soma de qᵢ−2pᵢ é a soma desses segmentos iniciais.
* Se |G|d_G≤2Q_G para toda classe, coloque inicialmente apenas os caminhos. Dentro de cada classe atribua qᵢ em ordem crescente às suas pontas da esquerda para a direita, levando pᵢ junto. Cada segmento final tem média de qᵢ pelo menos a da classe. Depois de cada ponta x, os vértices dos caminhos que ainda aparecem pertencem a braços com ponta posterior. Cobrando de cada braço posterior no máximo seu comprimento, a condição de cauda da reserva de R24299 vale com δ=0. Há k pais de entrada.

A primeira construção não requer adivinhar a ordem das pontas. Ao processar o vértice que encerra um caminho de comprimento d, retire o primeiro par ainda disponível da classe d e coloque seus qᵢ filhos pelo guloso de saída. A ordem dos vértices **processados** cresce estritamente, mesmo que a ordem em que ganharam imagem seja outra. Nenhum par precisa ser decidido antes de sua ponta ser processada. Se faltarem posições, complete arbitrariamente a associação dos pares ainda não decididos aos braços de suas classes. O histórico de decisões até a falta coincide então com o guloso da árvore fixa resultante, nas mesmas ordens locais dos filhos. O Teorema 12, ou a contagem de janelas da R24298 com núcleo unitário, exclui essa falta. Na segunda construção os pares só são atribuídos depois de todos os caminhos terem imagem.

**Corolário da coordenação.** Se todos os dᵢ são iguais, os pᵢ,qᵢ podem variar arbitrariamente. Há uma única classe. Quando Q≤2P ou D≤2Q valem respectivamente a primeira ou a segunda alternativa por grupos. No caso restante D>2Q>4P e a terceira alternativa na raiz basta. Esse argumento exige apenas multiplicidades positivas e nenhum limite de comprimento.

## Desconto pela distância já percorrida

Na segunda alternativa por grupos pode-se mesmo substituir d_G por d_G−h, onde h=⌊minᵢ dᵢ/(2k−1)⌋. Use o guloso crescente dos caminhos, em posições numeradas a partir de zero na raiz. Cada filho da raiz ocupa uma das 2k−1 posições seguintes, pois a raiz vence pelo menos k delas quando existem. Se houver menos posições, a própria conclusão de existência do guloso basta. Ao processar um vértice interno de um caminho, há no máximo k−1 posições posteriores já tomadas. De fato, em cada outro braço apenas o primeiro vértice com imagem ainda não processado pode estar adiante, e no próprio braço não há nenhum. Portanto o próximo passo desse caminho avança no máximo 2k−1 posições, pela mesma contagem mediana. Assim todos os braços alcançam profundidade h até a posição h(2k−1), no máximo a posição da primeira ponta. Cada braço com ponta posterior deixa no máximo d_G−h vértices depois da ponta examinada.

É possível testar uma versão mais precisa separadamente para cada comprimento x de ponta examinada. Ponha hₓ=⌊x/(2k−1)⌋. Para cada classe G e cada tamanho s de segmento final, considere

    s·max(0,d_G−hₓ) − 2·(soma dos s maiores qᵢ da classe).

Para cada x, some os máximos dessa expressão por classe sob as restrições abaixo. Se a soma for sempre não positiva, a reserva se aplica. Permita 0≤s≤|G|, exija s≤|G|−1 na classe de comprimento x, imponha s=0 quando d_G(2k−1)≤x e s=|G| quando d_G>x(2k−1). Com efeito, a ponta examinada ocupa uma posição entre x e x(2k−1). As restrições dão condições necessárias ao número de pontas posteriores em cada classe. A parte positiva do comprimento que sobrou limita a contribuição por braço e a atribuição crescente garante a soma dos maiores qᵢ. Para hₓ>d_G, use que o braço já terminou. Não há deslocamento de bloco nesse teste.
