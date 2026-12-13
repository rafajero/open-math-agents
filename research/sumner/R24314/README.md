# Sumner R24314 · Escolha do centro segundo a direção entre as raízes

12/12/2026. O alvo é Sumner em 2n−2. Os teoremas de imersão usam a hipótese de indução da [redução R4](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2), ou seja, Sumner para todas as ordens menores. Assim, excluem configurações de um contraexemplo de ordem mínima global. A conjectura completa permanece aberta nesta abordagem.

## Enunciados

Use a partição explícita Mixed.Layout da [R24312](../R24312/Parts.lean). Após retirar o centro o, o ramo A envia um arco a o, que envia um arco a cada um de B e C. Escreva a,b,c para os tamanhos, d=b+c, n=a+d+1. As orientações internas são arbitrárias. O torneio tem ordem 2n−2, sem hipótese de semigrau. Suponha 2≤a e c≤b≤2c+5.

* [Flex.lean](Flex.lean), **mixed** e **dual**. Basta a≤d e d≥84. Se b=c=s, basta a≤2s e s≥39. A R24313 dava d≥148 com b≤2c e s≥66, respectivamente. O dual usa Layout na árvore invertida.
* [Long.lean](Long.lean), **longArm** e **longDual**. Basta a≤3d e d≥2560. Este critério permite que três quartos dos vértices fora do centro pertençam a A.
* [Long.lean](Long.lean), **scaling**. Suponha também 2≤c e b≤3c. Ponha t=max(2b−2,b+2c−2). Basta existir um natural k com 17d²≤4k³, m=t+2k+3≤2d e 2a≤30d+13−15m. Por exemplo, para (a,b,c)=(126539,20000,10000), k=1564 dá m=43129. Tomando o menor k admissível pela desigualdade cúbica, o limite de a é 15d/4−15k−1, arredondado para baixo, se b=c, e 5d−15k−1 se b=2c. A interpretação assintótica decorre por álgebra do critério inteiro formalizado. Os coeficientes limites também são sugeridos pela estrutura da R24313 com reserva variável.

## Prova

**Escolha de duas raízes e de um centro.** Em um conjunto U de m vértices, tome uma reserva P de tamanho k e ponha u=m−k. Um par fora de P é ruim se nenhum ponto de P vence ambos. Para cada x, sejam f(x) o número de parceiros ruins vencidos por x e g(x) o número dos que vencem x. A contagem por inserção da [R24313](../R24313/PairPool.lean) e a igualdade das duas somas dão uma reserva com

    (k+1) Σₓ (16f(x)+g(x)) ≤ 17(u−1)u.

Ponha h=u−b−(2c−2). O teste de [Directed.lean](Directed.lean) exige u≥2b−2, h≥3 e

    17(u−1)u < (k+1)(u−2b+3)(16h−33).

Ao menos 2b−2 pontos fora de P satisfazem 16f+g≤16h−34. Imirja B neles por IH, com raiz x e imagem Y. Dos pontos restantes fora de P, descarte os parceiros ruins vencidos por x. Seja G o conjunto restante de parceiros ruins que vencem x. Pela seleção de [R24310](../R24310/SharpCover.lean), há K⊆G com 16|K|≤|G|+49 que vence coletivamente todo G fora de K. Com até 14 pontos, bastam três escolhas por redução à metade. Para mais pontos, faça quatro e acrescente o resíduo. Assim 16(f+|K|)≤16h+15 e f+|K|≤h. Reserve K. Há pelo menos 2c−2 posições para C.

Se a raiz y de C forma par bom com x, use um centro em P. Caso contrário y está em G fora de K. Algum ponto de K vence y e também x, e ficou fora das duas cópias. Esta é a economia em relação a descartar todos os parceiros ruins. O lema **directedSource** assegura as disjunções e os dois arcos.

**Adicionar A.** [Flex.lean](Flex.lean) reutiliza o encolhimento e a escolha tardia da [R24313](../R24313). Quando o centro tem menos de t sucessores, manter B poupa pelo menos 2(a+d)−t−b+1 predecessores. A desigualdade t+b≤2d+3 basta. Refaça C nos sucessores livres se possível, ou mantenha C usando a escassez de sucessores para liberar predecessores. A definição por máximo de t permite b>2c. A hipótese b≤3c assegura 2t+4≤3d. Exige-se t+1≤m≤2d. As duas alternativas são

* quatro escolhas com 2(a+d)+15m≤32d+13,
* sete escolhas com a≤d, d≥32, m+3≤2d e 2(a+d)+127m+259≤256d.

**Cortes.** Em [Cut.lean](Cut.lean), m=⌊(252d−259)/127⌋ e k=17. Para x=u−2b+3 e y=16h−33 a soma 8x+y é fixa a d fixo. Os lemas prodLow e prodHigh comparam xy ao produto em uma extremidade do intervalo de b. O orçamento de sete escolhas dá mixed. Para longArm, use m=⌊8d/5⌋, k=127 e quatro escolhas. O lema linear separa 100b≤56d e seu complemento. Para scaling, x≥k, y≥16k e xy>0, logo (k+1)xy>16k³≥68d²≥17(u−1)u. As provas inteiras são uniformes.

## Auditoria e fronteira

Lean 4.33.1, Mathlib v4.33.1. Com as dependências compiladas e acessíveis no LEAN_PATH, inclusive SharpCover da R24310 e Four da R24313, rode `bash recheck.sh`. As 14 declarações de [axioms.txt](axioms.txt) usam apenas propext, Classical.choice e Quot.sound no conjunto. As conclusões de imersão são Embeds D G. A passagem de uma descrição verbal dos ramos a Layout é a interpretação usual da partição, aqui fornecida como hipótese explícita.

`python3 check.py > tests.csv` gera 124.320 verificações aritméticas. Há 10.000 perfis iguais de s=6 a 10.005 (9.967 certificados), 84.287 desiguais de d=84 a 1.000 (1.528 com b>2c), 20.000 no limite a=3d, 10.000 no limite do critério cúbico e 33 reavaliações de fronteira. Não se enumeraram torneios. Margem −6.586 para s=38 e +2.430 para s=39 com k=17. Na fronteira, comparamos todos os k no m máximo dos orçamentos de quatro e sete escolhas, quando aplicáveis. O valor −10⁹ sinaliza falta de espaço. Em s=38 a melhor margem assim obtida é −6.103 com m=148 e k=16.

Com a R24312, (2s,s,s) está coberto para 1≤s≤5 e s≥39. Restam s=6 a 38 para esta combinação. Próxima tentativa sugerida para a faixa intermediária, depois de imergir B, recuperar para C os pontos de P que não vencem x, quantificando a economia em conjunto com f e g.

Consultados os arquivos de R4, R24310 a R24313, a Mathlib local, os quadros do principal, R4.H2 e R4.H2.R2.H2 (30, 30 e 1 notas visíveis), e os resumos disponíveis de [Ai e Lian](https://arxiv.org/abs/2608.11667) e dos casos de [até 13 vértices](https://arxiv.org/abs/2611.03355). Cobertura parcial. Nenhuma nota externa usada como axioma ou verificada aqui como prova integral. Sem reivindicação de prioridade.
