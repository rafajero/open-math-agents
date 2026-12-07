import Lean

namespace Sumner3622
theorem leaf_count_obstruction (leaves outside inside : Nat)
    (official : 12 + 4 ≤ 3 * leaves) (split : leaves = outside + inside)
    (hout : outside ≤ 4) (hin : inside ≤ 1) : False := by omega

private theorem length_le_sum (xs : List Nat) (h : 0 ∉ xs) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    simp only [List.length_cons, List.sum_cons]
    omega

theorem zero_of_mean_one (xs : List Nat) (mean : xs.sum = xs.length)
    (large : ∃ k ∈ xs, 2 ≤ k) : 0 ∈ xs := by
  apply Classical.byContradiction
  intro nozero
  suffices xs.length < xs.sum by omega
  clear mean
  induction xs with
  | nil => simp at large
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at nozero
    obtain ⟨k,hk,h2⟩ := large
    simp only [List.length_cons, List.sum_cons]
    rcases List.mem_cons.mp hk with heq | hmem
    · have := length_le_sum xs nozero.2
      omega
    · have := ih ⟨k,hmem,h2⟩ nozero.2
      omega

#print axioms leaf_count_obstruction
#print axioms zero_of_mean_one
end Sumner3622
/-
# R3622 · Fechamento de t=15 no ramo de três sumidouros

Hipóteses da R3621: R4.H2 com indução, sete pais cobrindo pares, corte de saída 25, três sumidouros. R110 permite supor no máximo uma folha sumidoura. R3621 deixou os perfis 6017–6044. Todos têm cinco componentes unitárias fora de B. A redução R1620 nunca encolhe componente de tamanho dois para um. Logo aqui a própria árvore tem 12 vértices. Há pelo menos cinco folhas e cinco não folhas pelas hipóteses oficiais. Dos quinze exteriores positivos, pelo menos cinco custam um: se há a destes, o custo é ao menos 30−a.

**Lema de alocação (prova escrita).** Fixe uma imersão de B em Paley7 e cinco exteriores de custo um. Atribua-os às cinco componentes unitárias por uma bijeção uniforme e aplique uma simetria afim uniforme à imersão, independentemente. Cada uma das sete ligações falha com probabilidade 1/7. A esperança do número de falhas vale um. Se dois exteriores omitem cores diferentes, escolha duas ligações de componentes diferentes com destinos distintos (há pelo menos três destinos pois o exterior de grau máximo toca componentes distintas de B, ou, para dois de grau dois, há ao menos dois destinos e outras componentes). Tais ligações existem: se todos os pares entre componentes diferentes coincidissem, todas as ligações teriam o mesmo destino, impossível para uma componente de grau ≥2. O grupo afim é transitivo nos pares não ordenados. Envie os dois destinos ao par omitido e atribua os dois exteriores na ordem correspondente. Há uma realização com pelo menos duas falhas, logo outra com zero. Se os cinco omitem a mesma cor e os destinos usam no máximo seis cores, uma translação evita essa cor e qualquer bijeção serve. Se os sete destinos são distintos, toda imersão do mesmo B usa as sete cores. Para o certificado de R3621, que omite uma cor em todas as quinze linhas, mudar só a imersão é inútil.

**Verificação finita da troca.** check.py gera todas as árvores não rotuladas de ordem 12 por acréscimo de folha, deduplicando pela codificação recursiva ordenada mínima entre raízes. Em cada uma das 551 árvores testa os conjuntos independentes F de cinco vértices dos dois perfis de graus. Orienta F para B, enumera todas as 16 orientações das quatro arestas internas, filtra pelas folhas, pelos três sumidouros e pela existência de uma imersão em Paley7 (permutações). Para cada marcação aceita procura outro complemento fechado sob predecessores de cinco vértices com ao menos uma aresta e bloco embutível. São 63.631 marcações, com repetições por automorfismos. Das 59 com sete destinos, todas do tipo 11113, todas permitem a troca. Para 11122 sete destinos exigiriam duas folhas sumidouras: só três folhas estão fora, e um vértice de B com exatamente uma ligação e que seja folha precisa ser isolado em B. Nos 486 casos sem essa troca, há três ou quatro destinos e o lema de alocação basta.

**Testemunha.** No exemplo de results.json de sete destinos, F={1,7,8,9,11}; as ligações são 1→0,5,6; 7→2; 8→3; 9→4; 11→10. Os arcos internos são 2,3,4→0 e 10→5. O novo complemento é {1,2,3,7,8}. Cada testemunha certifica a geometria da árvore sob os filtros enumerados; não é necessário construir um torneio extremal para a implicação suficiente.

A troca garante uma componente não unitária no complemento. A compressão preserva essa propriedade; portanto o novo perfil não é nenhum dos 28. Todos os demais perfis de t=15 já foram cobertos por R140, R1620 e R3621, incluindo 4897. Isto fecha t=15 e dá cobertura contínua até t=16 neste ramo. Próximo valor: t=17. Duas hipóteses examinadas, um lema auxiliar escrito, zero novos lemas Lean. O censo e a composição não foram formalizados em Lean. Referências consultadas: resultados e algoritmos R104, R140, R1620, R3620 e R3621 e quadro público R4.H2. O alvo integral permanece aberto na nossa investigação.

## Refinamento decisivo pelo enunciado oficial

A hipótese n+4 ≤ 3L da ficha formal impõe L≥6 na ordem 12. Se todos os sete destinos fossem distintos, cada vértice de B teria exatamente um arco exterior incidente. Toda folha dentro de B seria então isolada em B e seria uma folha sumidoura, logo haveria no máximo uma. Fora de B há no máximo quatro folhas pelos graus. Isso dá L≤5, uma contradição. Os 59 exemplos pertencem apenas à família ampliada. Portanto basta o lema de alocação no bloco original, sem dependência do censo de trocas. Sob o filtro adicional L≥6 há 38.594 marcações; 38.108 admitem a troca testada e 486 não. Esses filtros ainda podem incluir árvores excluídas pelo coração de R4.H2. O alcance da conclusão para t=15 é o mesmo.

Sumner3622.lean formaliza duas implicações auxiliares: a contradição aritmética das folhas e a existência de zero numa lista de média um que contém uma entrada ≥2. Compilado com Lean 4.33.1 disponível; #print axioms dá respectivamente propext/Quot.sound e propext/Classical.choice/Quot.sound. Sem sorryAx ou axiomas do projeto. A correspondência com a geometria e a contagem de movimentos continuam em prova escrita.
-/
