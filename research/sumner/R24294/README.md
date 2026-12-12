# R24294 · Centros adjacentes entre ligações longas

O alvo [R4.H2](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2) permanece aberto. Conservamos as definições de R24293. Numa árvore orientada de ordem n, removemos k folhas-sumidouro selecionadas com h≥2 pais distintos, deixando um núcleo de c=n−k vértices. O torneio tem 2n−2 posições.

## Uma posição adicional para o núcleo

[Extra.lean](Extra.lean) prova embeds_of_larger_core. Basta que todo subconjunto de c+h posições comporte o núcleo. Antes eram c+h−1. Como c+h≥2c−2 quando c≤h+2, a indução oficial para ordens menores basta nesse caso, por embeds_two_uncovered. Inclui centros ligados diretamente com uma única ligação de três arestas, qualquer orientação interna e multiplicidades positivas arbitrárias de folhas-sumidouro por centro. Reverter tudo dá o dual em prova escrita.

Escolha um prefixo U de r=c+h vértices por máximo grau de saída no torneio restante S, inicialmente de tamanho 2n−2. Se o restante for regular, prefira vencer o vértice escolhido imediatamente antes, quando possível. Sempre sobram pelo menos duas posições. Para P não vazio contido em U e W disjunto de P contendo todas as saídas de P fora de P, provamos

    |W| + |W ∖ U| ≥ |S| − r + [|P| ≥ 2 ou o primeiro escolhido pertence a W].

O argumento é indutivo, retirando o primeiro a. Se P={a}, use o grau de a e |W∩U|≤r−1. Se a pertence a W, sua retirada já paga uma unidade. O caso crítico é P={a,b} com igualdade na cota sem bônus. Nesse caso a indução impede que o próximo x esteja em W. Escrevendo w=|W|, temos |S|=2w+r−|W∩U|≥2w+2 e a vence no máximo w+1 posições. Para x diferente de b há ainda uma posição adicional fora de W, logo |S|≥2w+3. Então x vence pelo menos w+1 após remover a e vence também a, absurdo. Se x=b, seu máximo após a retirada é no máximo w, forçando regularidade e |S|=2w+2. Como w≥1, a perde para alguém. O desempate obriga b a vencer a, que agora vence no máximo w, absurdo.

Se C é a imagem do núcleo e P contém p imagens de pais, use W formado por C∖P e pelas b saídas de P fora de C. Segue

    2b ≥ 2k−h+p−2+[p≥2].

Como h≥2 e p≤h, segue por integralidade b≥k−h+p. Há pelo menos h−p folhas de pais omitidos. Hall completa a imersão.

## Verificação e limites

Lean 4.33.1, sete lemas em Tie, Bonus, Strict, ApplyBonus e Extra, com #print axioms nos arquivos e saídas em .log. Apenas propext, Classical.choice e Quot.sound. Importações locais pelas fontes das rodadas anteriores e infraestrutura R24277. Planejamento e prova escrita das estrelas por Astra 6.3 Alto, Tie e ApplyBonus por Sol 6.2 Alto, demais provas Lean e auditoria pela coordenação.

[audit.py](audit.py) verifica todos os 33.856 torneios rotulados de ordens 4 a 6 e 600 amostras de ordens 7 a 12. O desempate antigo perde o bônus em 1.362 testes. Pedir duas unidades para trios falha já na ordem 6, máscara 24 do script. Isso limita essa escolha gulosa e não refuta Sumner.

Ver [Argument.md](Argument.md) para a prova escrita independente da indução sobre estrelas e [star.py](star.py) para a classificação dos 380 perfis residuais de R24293. A amostra não esgota as misturas possíveis. Prioridade seguinte é permitir uma componente ramificada na ponta de uma ligação direta, preservando a reserva para o restante. As ligações de duas arestas e as folhas de sinais mistos aguardam.
