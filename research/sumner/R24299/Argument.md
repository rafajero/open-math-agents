# R24299 · Intercalação de duas florestas

**Prova informal auxiliar.** O resultado é para árvores orientadas em geral. A aplicação ao residual da Frente 1 utiliza a estrutura condicional de [R24298](../R24298/Argument.md). Não se conclui Sumner ou R4.H2 em geral.

## Enunciado

Em uma árvore orientada T, retenha uma subárvore conexa C de ordem c≥1. Cada componente restante deve ser uma arborescência dirigida para C ou a partir de C, incluindo nesse requisito o sentido da ligação. Escreva P,Q para os números de vértices fora de C nos lados de entrada e de saída, respectivamente. Oriente o parentesco pela distância a C. Sejam a₋ e a₊ os números de vértices com pelo menos um filho do lado respectivo, contando também os pais em C. Um pai no núcleo pode ser contado dos dois lados. Vale a₋≤P e a₊≤Q por escolha de um filho distinto por pai.

Tome uma ordem mediana do torneio de ordem 2n−2, n=c+P+Q. Separe um bloco central de M posições consecutivas com uma cópia de C, deixando L posições à esquerda e R à direita. Escreva

    L₀ = 2P+c−a₋−1,    R₀ = 2Q+c−a₊−1.

Se L≥L₀ e R≥R₀+1, a imersão de C se estende a T. Pode-se trocar o lado que recebe a vaga adicional. Com L=L₀ e R=R₀ a conclusão vale se ao menos uma das condições seguintes se verifica.

* M−c é par.
* A primeira posição do bloco é ocupada por um vértice de C sem filho externo de saída, ou a última por um de C sem filho externo de entrada.
* Uma das duas posições extremas do bloco ficou fora da cópia de C.

Em particular, se C cabe em qualquer torneio de ordem M, basta

    M ≤ a₋+a₊−1,

ou M=a₋+a₊ e M−c par. Com efeito, L₀+R₀+M=2n−2+M−a₋−a₊ e ambos os mínimos são não negativos. Para usar uma condição posicional na igualdade é preciso garantir a cópia adequada no próprio bloco.

## Contagem com posições bloqueadas

Considere o lado de saída, usando apenas o bloco e as posições à direita. Fixe b posições do bloco, distintas da cópia de C, como proibidas. Percorra a ordem a partir do início do bloco. Ao processar um pai coloque os filhos de saída, em ordem fixa, nas primeiras posições livres posteriores vencidas pelo pai. Prossiga mesmo se algum filho ficar sem imagem. Seja u o número de novas posições ocupadas pela floresta de saída dentro do bloco. Uma falha implica

    R ≤ R₀−1+b−u.                                            (1)

De fato, aplique a prova por janelas de [R24298](../R24298/README.md), contando as b posições proibidas como ocupadas inativas desde o início. Nenhuma propriedade das arestas entre posições inicialmente ocupadas é utilizada. Para as posições ocupadas H e seus ativos A,

    |H| ≤ c+b+Q−1,      |H∖A| ≤ c+b+Q−a₊−1.

A segunda cota usa a falta de alguma folha externa. Há precisamente M−c−b−u vazias no bloco. Cada vazia após o bloco tem um pai anterior que ainda precisa atingir essa posição ou uma posterior, pela cadeia até uma folha ausente. Escolha o último pai assim. Na janela que o exclui e vai até a vazia, todas as posições vencidas por ele estão ocupadas. Cada ativo na janela tem seu último filho ali mesmo, numa posição que o pai escolhido não vence, pois este teve prioridade. Essas últimas posições são distintas. A propriedade mediana dá portanto no máximo tantas vazias na janela quanto ocupadas inativas. Contando da direita para a esquerda, retire a janela toda ao encontrar uma vazia exterior, ignore as ocupadas isoladas e conte diretamente as vazias do bloco que sobrarem. Resulta

    M+R−|H| ≤ M−c−b−u + |H∖A|,

que dá (1). Para a entrada, inverta a ordem e todos os arcos, trocando R,R₀ por L,L₀. Cada segmento considerado preserva a propriedade mediana.

Na igualdade em (1), toda ocupada inativa deve entrar em uma janela e nenhuma vazia do bloco pode entrar. Em particular, a primeira posição do bloco, se ocupada, é ativa, pois toda janela começa estritamente depois de um ativo. Ainda mais, todas as vazias do bloco precedem todas as ocupadas desse bloco. Caso contrário, a última ocupada antes de uma vazia seria ativa, pois se pertencesse a uma janela esta alcançaria uma vazia do bloco. Ela vence a posição seguinte pela propriedade mediana em duas posições e teria colocado ali um filho. A versão de entrada troca primeira por última e preceder por suceder.

## Intercalação

Os dois procedimentos usam o mesmo bloco, mas exteriores separados. Inicie apenas com C. Em cada turno, execute o guloso do lado chamado até ele tomar **uma** vaga no bloco ou acabar de processar todos os pais do bloco, o que vier primeiro. Colocações no exterior próprio são feitas normalmente. Se a pausa ocorrer no meio da lista de filhos de um pai, retome exatamente naquele ponto. Ignore todas as vagas já tomadas pelo outro lado. Ao concluir o processamento do bloco esse lado é encerrado no centro e pode terminar no seu exterior. Nenhum pai exterior usa posição central.

Para cada lado, congele como proibidas as posições do outro já tomadas no instante em que ele próprio encerra o centro. Isso dá exatamente uma execução unilateral como em (1). Proibir desde o início uma posição tomada pelo outro lado mais tarde, mas antes do encerramento, não altera escolha anterior alguma, pois aquela posição não foi escolhida por este lado. Uma posição tomada pelo outro após o encerramento não precisa ser contada nem pode interferir no exterior. Esse congelamento em instantes diferentes é essencial.

Alterne os turnos, entrada primeiro. Quando um lado encerrar o centro, o outro continua sozinho. Em cada encerramento conte u vagas centrais tomadas pelo próprio lado e b pelo outro. Para a entrada vale b≤u, para a saída b≤u+1. De fato, enquanto ambos prosseguem, a entrada tem o mesmo número de vagas ou uma a mais. Após o primeiro encerramento o outro só aumenta a sua própria contagem. Pela versão de entrada de (1), falhar exigiria L≤L₀−1. Pela versão de saída, falhar exigiria R≤R₀. Sob L≥L₀ e R≥R₀+1 ambas são impossíveis.

## Sem a vaga adicional

Agora L=L₀ e R=R₀. Parta de contagens centrais iguais e simule o próximo turno de cada lado no mesmo estado. Se um deles encerrar o centro, sua margem basta e o outro prossegue sozinho, também com margem suficiente. Se tomarem vagas distintas, efetive ambas as escolhas. Cada um já teria ignorado a posição escolhida pelo outro. Repita com as contagens iguais novamente.

Resta o empate na mesma vaga p. Simule cada turno com p proibida, como se tivesse sido tomada pelo outro lado. Se algum deles toma uma vaga alternativa, dê p ao outro e a alternativa a esse lado. Ambos os históricos continuam válidos e voltamos à igualdade. Caso contrário, ambos encerrariam o centro ao ceder p. Se algum deles nessa simulação completa sua floresta, efetive a concessão correspondente. O vencedor continua sozinho, com mais vagas próprias do que bloqueadas, e por (1) também completa sua floresta.

Assim uma obstrução exigiria falha nas duas simulações que cedem p. Em ambas b=u+1, logo (1) é igualdade. Os conjuntos de posições ocupadas no bloco coincidem, incluindo p, ocupada como bloqueador nas duas simulações. A rigidez em direções opostas exclui qualquer vazia no bloco. Portanto M−c=2u+1. A primeira posição é ativa de saída, a última ativa de entrada. A primeira não pode ser um novo vértice de saída, que teria pai anterior, nem bloqueador, que seria inativo. Logo é do núcleo. Pelo mesmo argumento a última é do núcleo. Isso exclui precisamente as obstruções indicadas no enunciado. Cada repetição bem-sucedida do empate consome duas vagas, portanto o procedimento termina.

## Aplicações ao caso misto

Sob o pivô de saída ≤4, use as hipóteses e notações de [R24298](../R24298/Argument.md). Por aquela redução, ao procurar uma falha basta considerar a árvore J mínima das folhas-sumidouro, com os apêndices dirigidos para J. A reversão simultânea cobre o pivô de entrada pequena.

**Núcleo de todos os internos de J.** Tome para C esses internos, com c≥2. O lado de saída consiste nas folhas-sumidouro e a₊=h é o número de seus pais. O lado de entrada tem a₋=d+z, com d pontos de ligação distintos em J e z vértices não terminais nos apêndices, ou seja, com pelo menos um filho mais distante de J. A indução da frente fornece M=2c−2. Basta d+z+h≥2c−1, ou ≥2c−2 se c é par. O tamanho das famílias de folhas presas aos mesmos pontos é irrelevante.

**Quando J é arborescência de saída de raiz o**, em particular para I₀ trivial, seja ℓ o número de pontas de saída de C. O Teorema 12 de [Dross e Havet](https://arxiv.org/pdf/1812.05167) coloca C em M=c+ℓ−1 com o na primeira posição do bloco, cujo intervalo tem ordem mediana. Cada ponta tem uma folha-sumidouro, logo h≥ℓ. Basta

    d+z+(h−ℓ) ≥ c−1,

desde que, em caso de igualdade, o não tenha folha-sumidouro própria ou ℓ seja ímpar. Em particular **d+z≥c−1 sempre basta**. A única igualdade relevante nesta última condição ocorre com h=ℓ, quando a raiz não tem folha própria, pois c≥2. Isso inclui o exemplo de 61 vértices de R24298, com c=6, ℓ=h=d=5, z=0. Seus 20 predecessores e 35 sucessores usam L₀=40, R₀=70 com M=10. A mesma prova permite apêndices de entrada arbitrários nos cinco filhos.

**Podando também ramos de saída inteiros.** Ainda com J arborescência de saída, retenha qualquer subárvore conexa C de J contendo o e todos os pontos de ligação, sem as folhas-sumidouro. Para c≥2 ela continua uma arborescência de saída. Se s são os internos de J omitidos e h os vértices de C com ao menos um filho em J fora de C, agora a₊=s+h, h≥ℓ e a₋=d+z. Basta substituir h por s+h na desigualdade anterior. Na igualdade use ℓ ímpar ou ausência de filho de o em J fora de C. Em especial d+z+s≥c−1 basta. Para c=1 o critério inicial com M=1 vale sempre que os dois lados são não vazios.

**Limite deste avanço.** Em J com raiz o e cinco braços dirigidos com três internos por braço, ponha sete folhas-sumidouro e quatro folhas-fonte na ponta interna de cada braço. Todo núcleo em J contendo o e os pontos de ligação contém os 16 internos. Para esse núcleo d=h=ℓ=5, z=0, e a₋+a₊=10<c=16. Também não basta o teste de R24298 na raiz o, com k=1, E=15 e a=16. Isso só limita esses dois critérios. Resta aproveitar as posições dos trechos dirigidos sem apêndices para pagar parte do núcleo, ou usar cortes que permitam separar um ponto de ligação do restante. Nenhum torneio foi proposto como contraexemplo.

## Ganho pelos internos antes da primeira âncora

Pode-se pagar uma parte adicional do núcleo. Suponha P,Q positivos. Na cópia escolhida de C, conte g₊ vértices de C antes do primeiro pai com anexo de saída, e g₋ vértices de C depois do último pai com anexo de entrada. São contagens de vértices, sem incluir lacunas. Então basta

    L ≥ L₀−g₋,    R ≥ R₀−g₊,

com uma unidade de folga em pelo menos um dos lados, ou com M−c par. Na formulação uniforme, se a cópia em qualquer bloco de tamanho M garante ao menos G₋, G₊ nessas contagens, basta M≤a₋+a₊+G₋+G₊−1, admitindo a unidade seguinte quando M−c for par.

De fato, na direção de saída nenhuma âncora de janela pode preceder o primeiro pai do núcleo com anexo de saída, pois todos os demais ativos externos são colocados depois do seu ancestral no núcleo. Os g₊ vértices ocupados inativos anteriores não pertencem a janela alguma. Pode-se subtrair g₊ de |H∖A| na soma de vazias. O argumento inverso subtrai g₋. As provas com folga se mantêm literalmente com esses mínimos diminuídos.

Na igualdade dos novos limites, no empate em p, se ambas as concessões falhassem, nenhuma vazia do bloco poderia entrar em uma janela, e toda ocupada inativa exceto os g da respectiva contagem precisaria pertencer a uma janela. Na saída, p é um bloqueador inativo, distinto do núcleo. Se houvesse uma vazia depois de p no bloco, a última ocupada antes dela e a partir de p seria ativa, pois não poderia pertencer a janela e já estaria depois do primeiro pai de saída. Ela teria usado a vaga imediatamente seguinte. Assim não há vazia após p. Invertendo os sentidos, tampouco há vazia antes de p. De novo M−c=2u+1, o que prova o critério par sem exigir rigidez nas extremidades inativas.

No caso de C dirigido a partir de o, use o guloso crescente do Teorema 12. Se δ é a menor distância de o a um vértice de C com algum filho externo em J, então g₊≥δ, pois seus ancestrais no núcleo o precedem. Mantendo as notações da poda de ramos, basta

    d+z+s+(h−ℓ)+δ ≥ c,

admitindo c−1 se ℓ for ímpar. Este ganho depende da posição dos anexos. No exemplo com cinco braços de três internos ele dá somente δ=3 e a desigualdade ainda falha.
