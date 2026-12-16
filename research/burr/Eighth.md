# Duas bifurcações até a oitava posição na cota de Burr

Rafael Jerônimo de Lima e Silva (@rafajero) com Codex · 15/12/2026 · P02.1.4, L13.5, BU

[Lean consolidado](https://github.com/rafajero/open-math-agents/blob/5ecca6ca94c417a21dbff1b89fb4fb6cca3aa282/research/burr/BTandBU.lean) · [Prefixos de BS](ExternalPrefix.md) · [Código anterior de BT](https://github.com/rafajero/open-math-agents/tree/4e3ae483309df227f1eb734867c23775e43e1fd5/research/burr/BT)

O arquivo Lean único importa BSFinal. A parte da oitava posição começa depois da declaração seventh. Os resultados principais são windowBound e eighth. A demonstração da posição 7 está reproduzida no apêndice.

## Resultado

Na espinha dirigida x(c) → … → x(0), escolha dois índices positivos distintos i < j ≤ c. De cada vértice escolhido sai um arco para sua própria ponta. Cada ponta recebe arcos de pelo menos uma folha privada. Não há outras folhas. Escreva b para a soma das duas cargas e k=c+b+3.

Todo digrafo finito cujo grafo subjacente tem número cromático pelo menos

$$2k-2+\max(0,j-8)$$

contém uma cópia dessa árvore. A cópia pode ter arcos extras. A declaração `windowBound` usa um limite r≥j para as posições e trata também os subdigrafos geradores do padrão. A especialização `eighth` resolve os 28 pares até 8 na cota original. Os sete pares novos têm j=8. O caso geral de Burr e R1.H2 permanecem abertos.

## 1. Como obter um prefixo mais longo sem gastar cores

Inverta o hospedeiro e remova um dos dois sentidos de cada digão. Em A, assimétrico, precisamos de uma espinha a partir de x(0), com dois pais diferentes que apontem para os pivôs e para as respectivas folhas. Deixe x(0) para o fim. A parte ainda procurada tem c vértices. Os índices nessa parte começam em zero. Ponha D=b+c−1 e admita s cores extras, com os índices dos pivôs menores que s+8. Basta c≥s+8, pois para c≤7 há a prova anterior e nos demais casos podemos reduzir s a min(s,c−8).

Pela reserva B205 escolhemos F com expansão para dois pais, de parâmetro D. Fora de F, a saída global é no máximo D. Se F não for colorível com c+2(b+2)+s cores, B206 fornece em F um caminho com c vértices e listas de antecessores externos ao caminho satisfazendo

$$2|L_a|+a\ge 2b+5+s.$$

Nos dois índices pedidos a lista mais cedo tem pelo menos duas opções e a outra tem pelo menos uma, inclusive quando b=2. No início sobram pelo menos b+3 opções para restaurar x(0). Usamos Hall, a expansão de F e B210. Ver [insideTwo](BTandBU.lean).

No outro caso tome um núcleo Z não colorível com 2D+5+s cores, de grau total mínimo pelo menos esse valor. Cada ponto de Z fora de F tem pelo menos c+b+2 entradas globais. Para v fora de F conte h(v) entradas de F. Em Z fora de F maximize a soma dos postos f da construção B231, com crédito s+8 se h≥2 e h caso contrário. Um posto positivo exige que posto mais crédito exceda s+8 e deve ser precedido por um posto uma unidade menor, salvo no posto 1. Um caminho de c postos consecutivos já resolve por Hall. Na ausência dele, os postos positivos usam no máximo c−1 cores próprias, disjuntas das de F. Até o posto s+7, todo ponto marcado tem pelo menos duas entradas de F.

**Nova extensão da classe s+6.** Entre os pontos de posto zero com h≥1 que recebem um arco do posto s+5, escolha um conjunto independente P maximal sujeito a não ter vizinhos na classe de posto s+6. Atribua a P a cor dessa classe. O número total de cores não aumenta. Um ponto de P também encerra um prefixo de s+6 pontos, podendo ter apenas um pai em F no último lugar. Os postos originais continuam a testemunhar os caminhos antigos. Ver [enlarge e paint](BTandBU.lean) e [harvest](BTandBU.lean).

Pelo argumento de extensão mínima de B211, resta um conjunto não vazio U de pontos sem cor. Para x em U, a soma de sua entrada e saída internas mais o número de cores vizinhas na parte pintada é pelo menos 2D+5+s. Inclua as cores alcançadas por saídas no custo da saída global. Sobram h(x) e as cores recebidas dos postos, incluindo a extensão P. A regra de promoção dá h(x)≤1 e posto mais h(x) no máximo s+7 para cada predecessor marcado. A classe ampliada também respeita essa conta.

Segue que a entrada interna é pelo menos D−2. Quando é menor que D, o custo pago pelas entradas coloridas é pelo menos s+6. Chega então um prefixo externo de comprimento n entre s+5 e s+7. Se a saída interna supera a entrada, necessariamente **n≥s+6**. Com efeito, na ausência de um prefixo longo, h(x)=1 e chega o posto s+5. A maximalidade de P dá uma adjacência à classe s+6 ampliada. Um arco que chega fornece o prefixo longo. Um arco que sai força a saída interna a ser no máximo D−1, enquanto a entrada interna é pelo menos D−1 pela conta com custo até s+6. Ver [accessTwo](BTandBU.lean) e [routeTwo](BTandBU.lean).

## 2. Por que dois pais consecutivos bastam

Ponha m=D−2 e l=c−(s+6), de modo que m=l+b+3+s. Por B236, em uma parte não vazia S de U fechada por antecessores existe um sucessor g que percorre arcos e tem os primeiros m iterados distintos a partir de cada ponto de S. As entradas internas não mudam e as saídas internas só diminuem.

Para x em S, use Q(x) formado pelos primeiros l pontos da órbita, incluindo x. Chame de livre para v um pai y em S fora de Q(x) que aponta a v e tem b saídas em S fora de Q(x). Se x tem excesso de saída, depois do prefixo de n pontos a cauda precisa de no máximo l pontos. Só x e g(x) podem ser pivôs internos. Dois pais livres distintos nesses dois lugares bastam. O prefixo tem pelo menos uma opção em F em cada ponto e duas antes do último. B233 completa as folhas privadas sem colisões e restaura x(0). Ver [separate](BTandBU.lean) e [joinOrbit](BTandBU.lean).

Se ninguém em S tem excesso de saída, a igualdade das somas de entrada e saída torna iguais os dois graus em cada ponto. Se a entrada é sempre pelo menos D, aplica-se B213. Caso contrário, há um prefixo de pelo menos s+5 pontos. Use a cauda real de c−n pontos. Sobram pelo menos b+2 entradas e saídas fora dessa cauda em S, suficientes para ambos os pais internos em quaisquer posições pedidas. Ver [ample](BTandBU.lean) e [solve](BTandBU.lean).

## 3. Lema geral de contagem e colisões

A seguir d≥2, a entrada interna é pelo menos m, a saída interna é no máximo m+d e m≥l+b+2d−1, com l≥2. A aplicação acima toma d=2. Escreva X para os pontos de saída maior que a entrada. Suponha X não vazio e que, para todo x em X, falte um par de pais livres distintos para x e g(x).

Escolha t(x)=x quando a primeira lista é vazia. Caso contrário, escolha t(x)=g(x). Nesta última situação, todo pai livre da segunda lista coincide com o primeiro pai escolhido e aponta também para x. Assim t(x) sempre tem no máximo um pai livre.

**Injetividade.** Se x e y são distintos em X e t(x)=g(y), então y está fora de Q(x). Se estivesse dentro e fosse diferente de x, o segmento posterior a x passaria pelo alvo e voltaria a y antes de completar m pontos na órbita de y. A saída de y é suficiente para torná-lo livre. Logo t(x)=g(x) e y aponta para x. Se os dois alvos coincidissem, pelo menos um seria da forma g(y). Repetindo o argumento no sentido oposto teríamos também x apontando para y, impossível. Ver [distinctTwo](BTandBU.lean).

Conte pares (x,y) em que y está fora de Q(x), aponta para t(x) e tem menos de b saídas fora de Q(x). Há pelo menos b+d+1 por x. De fato, só l−1 antecessores podem estar em Q(x), pois o alvo pertence ao segmento e não aponta para si, e no máximo um antecessor externo é livre.

Fixe y contado, escreva O para suas saídas em S e T para os alvos que lhe foram cobrados. Escolha um segmento testemunha de l pontos e chame H ao conjunto de índices nele que não pertencem a O. Há no máximo b−1 saídas fora do segmento, logo

$$|H|+2d\le m-|O|.$$

Cada alvo de índice j≥b+d no segmento precisa de pelo menos d índices de H nos b+d lugares imediatamente anteriores. Com efeito, pela simplicidade da órbita, desses lugares só o início x da testemunha do alvo pode pertencer a Q(x). Outros b−1 no máximo são saídas de y fora de Q(x). Cada índice ausente contribui para no máximo b+d intervalos. Contando separadamente os primeiros b+d lugares e as saídas externas, temos

$$d|T|\le d(b-1)+d(b+d)+(b+d)|H|\le (b+d)(m-|O|).$$

A desigualdade vale com parte positiva à direita também para quem nada paga. A soma das partes positivas de m menos a saída é no máximo d|X| pela dupla contagem dos arcos. A injetividade de t dá no máximo (b+d)|X| pares, abaixo dos (b+d+1)|X| obrigatórios. Isso prova [consecutive](BTandBU.lean). A parte aritmética aparece em [holes e countBands](BTandBU.lean), [intervalBill](BTandBU.lean), [required](BTandBU.lean) e [noDefect](BTandBU.lean).

## Limites e reprodução

Para (8,9), b=2 e s=0, a estimativa do primeiro ramo ainda permite duas listas unitárias iguais. Isso refuta a suficiência da estimativa isolada. Nenhum contraexemplo à conjectura foi produzido. No outro ramo, para trocar d=2 por d=3 com o mesmo prefixo, a folga m−l cai para b+2 e a contagem demonstrada pede b+5. Além disso, um terceiro alvo pode ser necessário. É preciso aumentar a flexibilidade na escolha do caminho.

A validação formal usa Lean 4.33.1, Mathlib v4.33.1, o verificador do kernel e a impressão das dependências das 27 declarações. O teste finito independente produz 510 perfis, incluindo 450 cópias explícitas de torneios com a cota cromática exata de cada teste, 40 perfis de intervalos com 674.688 subconjuntos e 20 controles das listas. A prova não depende dessa amostra.

## Apêndice A · Caso anterior com duas posições até sete

### Enunciado e convenções

Considere a espinha dirigida x(c) → … → x(0). Em duas posições distintas entre 1 e min(c,7), acrescente um arco de x(i) a uma ponta própria e uma ou mais folhas privadas com arcos para essa ponta. Há b folhas privadas ao todo, com b≥2, e k=c+b+3 vértices. Demonstramos que todo digrafo finito cujo grafo subjacente tem número cromático pelo menos 2k−2 contém a árvore, inclusive qualquer subdigrafo gerador da forma. Em Lean a forma é `Window c 2 b 7 T`. Não há restrição adicional sobre a ordem ou os graus do hospedeiro. A conjectura de Burr para todas as árvores orientadas e a hipótese completa R1.H2 têm escopo mais amplo.

A orientação A a seguir é a inversa do hospedeiro, mantendo uma só direção de cada digão. Ela é assimétrica e preserva o grafo subjacente. Nessa orientação, a espinha segue de x(0) a x(c), cada pai aponta para o respectivo pivô e para suas folhas privadas. A posição 0 será restaurada por último. O caso c≤6 segue de B214 ou B226. No restante, c≥7.

### 1. Transferência de BS e escolha do conjunto de trabalho

Escreva D=b+c−1, m=D−1 e l=c−5. Assim m=l+b+3. Para um conjunto W, escreva i_W(v) e o_W(v) para as entradas e saídas internas e N⁺_W(v) para o conjunto de sucessores em W.

O lema [`route`](BS/BSRoute.lean), já entrega a cópia ou fornece conjuntos Z, F, U. O conjunto F é uma reserva de pais com expansão de parâmetro D para duas pontas. O conjunto U é não vazio e está em Z fora de F. Cada vértice de Z fora de F tem pelo menos c+b+2 antecessores no hospedeiro. Em U temos i_U(v)≥m e o_U(v)≤D. A segunda desigualdade vale até para a saída global.

Para todo x∈U com i_U(x)=m, a propriedade `Entry` dá um prefixo externo dirigido de n(x) pontos, com n(x) igual a 5 ou 6, seguido de arco a x. O prefixo está em Z fora de F e U, e cada ponto do prefixo recebe ao menos duas entradas de F. Quando n(x)=5, x recebe ao menos uma entrada de F. A função desse prefixo é permitir ao pai de F cobrir o pivô anterior ao sétimo.

Pelo lema `longLoop` da primeira parte obtemos um ciclo dirigido de pelo menos m pontos em U. Sua função sucessor tem os primeiros m iterados, contando o tempo zero, distintos a partir de todo ponto do ciclo. Maximize o tamanho de uma parte S de U com uma função g que leva S em S por arcos de A e possui essa propriedade em S. A condição só requer os valores da função em S, podendo-se defini-la arbitrariamente fora. Se y em U fora de S aponta a z∈S, estenda a função com g(y)=z e mantenha seus valores em S. Os caminhos antigos ficam intactos. O novo caminho de m pontos começa em y e continua nos primeiros m−1 pontos do caminho de z, logo é simples. Isso contradiz a maximalidade. Assim S é fechado por antecessores em U.

As entradas em S continuam iguais às de U. A propriedade `Reached` restringe-se de U a S, pois os prefixos que evitam U evitam S e a conta de entrada é a mesma. Para facilitar a leitura, escreva i=i_S e o=o_S. Se não há fonte de excesso positivo, aplica-se a divisão da primeira parte, em `splitDegree`. Quando todos os semigraus internos são ≥D, conclui-se por B213. No outro caso existe um ponto de entrada m e todos os semigraus internos são ≥m, bastando `easyTail` de B235 e `withTail` de B233. Esse é o caso equilibrado, já sem limite de ordem na passada BS.

### 2. Candidatos e caudas

Daqui em diante X={x∈S : i(x)=m e o(x)=D} é não vazio. Fixe para cada fonte x∈X seu prefixo da primeira parte e escreva

$$
Q_x=\{g^j(x)\mid 0≤j<l\},\qquad
z(x)=g^{6-n(x)}(x).
$$

O alvo z(x) é x para n=6 e g(x) para n=5. O ponto que ocuparemos na posição 7 é exatamente z(x). A cauda realmente usada no caminho tem c−n pontos, os primeiros da órbita de x. Ela é Q_x inteiro para n=5 e perde seu último ponto para n=6. Como c≥7, z(x) pertence ao recorte em ambos os casos.

Suponha que a cópia falhe. Para cada x∈X chame de candidato um y∈S com y→z(x) e y∉Q_x. Então

$$
|N^+_S(y)\setminus Q_x|≤b-1. \tag{1}
$$

De fato, se houver b saídas fora de Q_x, elas evitam a cauda efetiva e, por pertencerem a S, também evitam o prefixo externo. O próprio y está fora da espinha e de F. O primeiro pivô tem um pai de F disponível e y atende ao sétimo. O lema `mixedPair` de B233 já aceita b saídas globais fora da espinha encurtada. Junto com `buildMixed`, aloca por Hall os pais e as folhas, levando em conta a possível aresta entre os dois pais, e restaura a posição 0. Basta adaptar o último argumento de `joinPair` para fornecer as saídas disponíveis diretamente. Se ambos os pivôs estiverem antes da posição 7, o mesmo lema escolhe os dois em F.

### 3. Injetividade do alvo e contagem inferior

Se duas fontes distintas têm o mesmo alvo, alguma delas y satisfaz g(y)=z(x), com y≠x. O conjunto Q_x está contido na união de {x} com os primeiros l pontos da órbita de z(x). Se y pertencesse a Q_x, teríamos y=g^j(z(x))=g^{j+1}(y) com j<l, o que contraria a simplicidade até m pontos, pois l<m. Isso vale inclusive quando z(x)=x. As D saídas de y deixam ao menos D−l=b+4 fora de Q_x, contradizendo (1). Portanto z é injetiva em X.

Para cada y∈S seja a(y) o número de fontes de que y é candidato. Como z(x) não envia arco a si próprio, ao menos m−(l−1)=b+4 antecessores de z(x) estão fora de Q_x. Contando por colunas,

$$
\sum_{y∈S} a(y)≥(b+4)|X|. \tag{2}
$$

### 4. Limite local por pai

Fixe y com a(y)>0 e escolha uma fonte x₀ de que ele seja candidato. Ponha q_j=g^j(x₀) para 0≤j<l e H={j<l : y não aponta a q_j}. Pelo limite (1), no máximo b−1 saídas de y em S estão fora de Q_{x₀}. Por isso, em Q_{x₀} há pelo menos o(y)−(b−1) saídas de y. A simplicidade da órbita dá

$$
|H|+o(y)≤l+b-1,\qquad |H|+2≤m-o(y). \tag{3}
$$

No máximo b−1 dos alvos que y atende estão fora de Q_{x₀}, pela injetividade de z. Para os alvos dentro dessa cauda, seja j um índice com q_j=z(x) e y candidato a x. Afirmamos que j≤b ou algum dos índices entre j−b−1 e j−1 pertence a H.

Se não fosse assim, os b+1 pontos imediatamente anteriores a q_j seriam saídas de y. Os b+1 pontos, seguidos dos l primeiros pontos da órbita de q_j, formam os primeiros b+1+l≤m pontos da órbita iniciada em q_{j−b−1}. Por isso são distintos. Não se exige que essa órbita mais longa esteja no recorte Q_{x₀}, apenas que seu início pertença a S. Se n(x)=6, nenhum desses b+1 pontos pertence a Q_x. Se n(x)=5, só o próprio x pode pertencer a Q_x. Em ambos os casos sobram b saídas fora de Q_x, contra (1).

Logo os índices desses alvos pertencem a

$$
[0,b+1)\ \cup\ \bigcup_{i∈H}[i+1,i+b+2).
$$

São |H|+1 intervalos de b+1 inteiros cada. Contando também os alvos externos e usando (3), obtemos

$$
a(y)≤(b+1)(|H|+1)+b-1≤(b+1)(|H|+2)≤(b+1)\max(0,m-o(y)). \tag{4}
$$

A última desigualdade também vale quando a(y)=0. A parte positiva é a subtração truncada dos naturais em Lean. Para o fechamento, a formalização em `segmentBill` e `senderBound` pode usar a consequência mais fraca a(y)<(b+4) max(0,m−o(y)) quando a(y)>0. Nesse caso, (2) e X não vazio garantem que pelo menos um termo é positivo e a soma é estritamente menor que (b+4)|X|.

### 5. Orçamento e conclusão

A desigualdade pontual

$$
\max(0,m-o(y))+o(y)≤i(y)+\mathbf{1}_X(y)
$$

segue de i(y)≥m e o(y)≤m+1. A única possibilidade de o(y)>i(y) é precisamente y∈X. As somas dos graus internos de entrada e saída são iguais por dupla contagem, como em B234, `crossing`. Logo a soma das partes positivas de m−o(y) é no máximo |X|. Com (2) e (4) resulta

$$
(b+4)|X|≤\sum_{y∈S}a(y)≤(b+1)|X|,
$$

o que é impossível para X não vazio. Assim os dados da primeira parte implicam `Placed`. A reversão e a poda, como na [redução anterior](BR/BRResult.lean), transferem a cópia ao digrafo original sem aumentar a cota cromática.



## Apêndice B · Verificação independente dos perfis de BU

Execute o código a seguir em Python 3.10 ou posterior com as asserções habilitadas.

```python
"""Finite controls for BU, independent of the Lean proof. Requires Python 3.10+."""
from pathlib import Path
import csv,io,sys,random
from collections import Counter
from itertools import combinations
if not __debug__:raise SystemExit("Enable assertions")
buf=io.StringIO(newline="")
wr=csv.writer(buf,lineterminator="\n")
wr.writerow(("perfil","grupo","c","b","i","j","via","testemunha"))
seen=set()
cnt=Counter()
def log(group,c,b,i,j,mode,info):
    u=f'{group}-{c}-{b}-{i}-{j}-{mode}'
    assert u not in seen
    seen.add(u);cnt[group]+=1
    wr.writerow((u,group,c,b,i,j,mode,info))

def segments(l,b,d,extra):
    m=l+b+2*d-1
    N=m+extra
    g=[(i+1)%m for i in range(m)]+[0]*extra
    def orbit(i):
        q=[]
        for _ in range(m):
            q.append(i);i=g[i]
        assert len(set(q))==m
        return q[:l]
    Q=[orbit(i) for i in range(N)]
    masks=[sum(1<<v for v in q) for q in Q]
    aim=[(1<<i)|(1<<g[i]) for i in range(N)]
    late=valid=0
    for O in range(1<<N):
        X=[x for x in range(N) if (O&~masks[x]).bit_count()<b]
        if not X: continue
        valid+=1
        T=0
        for x in X:T|=O&aim[x]
        assert d*T.bit_count() <= (m-O.bit_count())*(b+d)
        for p in X:
            h={i for i,v in enumerate(Q[p]) if (1<<v)&O==0}
            assert O.bit_count()+len(h)<b+l
            J=[i for i in range(b+d,l) if T&(1<<Q[p][i])]
            late+=len(J)
            assert len(J)*d <= len(h)*(b+d)
            assert all(sum(i<j<=i+b+d for i in h)>=d for j in J)
    log('BU-intervalos',l,b,d,extra,'exato',f'm={m} subsets={1<<N} válidos={valid} tardios={late}')
    return (1<<N),late

def checkcopy(c,b,i,j,load,mode):
    # A is the reversed host. Every test uses a tournament at the exact claimed threshold.
    k=c+b+3
    N=2*k-2+max(0,j-8)
    rnd=random.Random((c*100000+b*1000+i*30+j)*10+load)
    A=[set() for _ in range(N)]
    for x,y in combinations(range(N),2):
        forward=(mode=='transitivo' or (mode=='aleatório' and rnd.getrandbits(1))
          or (mode=='circular' and 2*(y-x)<=N))
        if forward:A[x].add(y)
        else:A[y].add(x)
    assert all((x in A[y])!=(y in A[x]) for x,y in combinations(range(N),2))
    inc=[{y for y in range(N) if x in A[y]} for x in range(N)]
    edges=[(h,h+1) for h in range(c)]+[(c+1,i),(c+2,j)]
    edges.extend((c+1+(h>=load),c+3+h) for h in range(b))
    assert len(edges)==k-1
    # backtrack on two parents, then the spine and the private leaves.
    order=[c+1,i]+list(range(i+1,j+1))+[c+2]+list(range(j+1,c+1))+list(reversed(range(i)))+list(range(c+3,k))
    assert set(order)==set(range(k))
    f={};free=set(range(N))
    def seek(t):
        if t==len(order):return True
        v=order[t];opts=free.copy()
        for x,y in edges:
            if v==x and y in f:opts&=inc[f[y]]
            if v==y and x in f:opts&=A[f[x]]
        options=sorted(opts,key=lambda x:(-len(A[x]) if v in [c+1,c+2] else (abs(len(inc[x])-N//2+((i+j)//2-v)) if v<=c else x),x))
        for a in options:
            f[v]=a;free.remove(a)
            if seek(t+1):return True
            free.add(a);del f[v]
        return False
    if mode=='transitivo':
        # topological numbering avoids enumerating failed starts
        f={x:u for u,x in enumerate([c+1,c+2]+list(range(c+1))+list(range(c+3,k)))}
    else: assert seek(0)
    image=[f[x] for x in range(k)]
    assert len(set(image))==k and all(f[x] in A[f[y]] for y,x in edges)
    log('BU-cópia',c,b,i,j,mode+str(load),f'N={N} carga={load}+{b-load} imagem={image}')

def main():
    total=late=0
    for l in [2,4,6,8]:
        for b in [2,3]:
            for d in [2,3,4]:
                for extra in [0,2]:
                    if l+b+2*d-1+extra>16:continue
                    u,v=segments(l,b,d,extra)
                    total+=u;late+=v
    assert late>0
    for j in [8,9,11]:
        for c in [j,j+3]:
            for b in [2,4]:
                for i in range(1,j):
                    for load in [1] if b==2 else [1,3]:
                        for mode in ['transitivo','aleatório','circular']:
                            checkcopy(c,b,i,j,load,mode)
    for s in range(5):
        for b in [2,3,7]:
            for i,j in combinations(range(1,9+s),2):
                seats=[max(0,(2*b+5+s-(v-1)+1)//2) for v in [i,j]]
                assert seats[0]>=2 and seats[1]>=1
            log('BU-Hall',8+s,b,7+s,8+s,'vagas',str(seats))
    # A boundary of the slot estimate alone, not a counterexample to Burr.
    for s in range(5):
        i,j=8+s,9+s
        lower=[(9+s-(v-1)+1)//2 for v in [i,j]]
        assert lower==[1,1]
        L=[{0},{0}];assert all(len(q)>=n for q,n in zip(L,lower)) and len(L[0]|L[1])<2
        log('BU-limite',9+s,2,i,j,'contraexemplo','listas abstratas {0} e {0}')
    print(cnt,len(seen),'subsets',total,'late',late)
    Path(sys.argv[1] if len(sys.argv)>1 else 'sample_BU.csv').write_text(buf.getvalue())
if __name__=='__main__':main()

```
