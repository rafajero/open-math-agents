# R24132 · Fechamento da última faixa do corte 25

Nas hipóteses oficiais e indutivas de R4.H2, três sumidouros, sete pais cobrindo pares e corte de saída 25, todos os 136 perfis residuais de t=25 admitem imersão, em toda ordem admissível. Como t≤25, isso encerra o ramo condicional. Não se supõe que todo caso de R4.H2 possua esse conjunto de pais. O teorema principal de Sumner continua aberto.

## Agrupamento e reserva

Dos 873 perfis mínimos não triviais de t=25 da R1620, restavam 136 estruturas distintas. O único vetor de custos é (25,0,0,0): cada positivo omite exatamente uma cor. As estruturas se distribuem em 19 partições dos dez vértices exteriores da árvore. Agrupadas por número mínimo W de vagas, as contagens são 36 com W=10, 36 com W=11, 40 com W=12, 20 com W=13 e quatro com W=14. Todas têm ordem mínima 17. No torneio de ordem 32 há 25 sítios fora do Paley de sete, todos positivos; nenhum dos perfis tem sítio universal na ordem mínima. Em ordem 17+k há 2k sítios universais.

Uma componente de ordem mínima a pede w=max(1,2a−2) vagas com as mesmas exigências de fronteira. No censo residual, W≤14, a soma das incidências de cores nas vagas é ≤34, as vagas com mais de uma cor são ≤11 e a união das suas cores tem tamanho ≤4. O código confere diretamente as cotas, usando os graus de ligação como majorantes. Seja p a maior frequência de uma cor omitida pelos 25 positivos.

## p≤11: reservar primeiro as demandas múltiplas

Toda vaga simples tem pelo menos 25−11=14 candidatos positivos. Somando nas sete translações, cada omissão pode atingir a união das demandas múltiplas em até quatro translações. Em alguma delas há no máximo ⌊100/7⌋=14 positivos incompatíveis com essa união. Os pelo menos onze restantes permitem preencher as vagas múltiplas. Depois completam-se as simples por escolha sucessiva.

## 12≤p≤19: Hall no bloco de sete

Escolha uma cor x fora da união das demandas múltiplas que ocorra em no máximo quatro vagas simples. Há pelo menos três cores fora dessa união e no máximo 14 vagas no total. Mande x para uma coluna P de frequência p. Para uma segunda coluna S mais frequente, distinta de P, os três movimentos afins de multiplicadores 1,2,4 que mandam x a P têm três preimagens distintas de S. Alguma dessas cores aparece em no máximo onze vagas: o total de incidências é no máximo 34. Fixe esse movimento. Com f(c) para a frequência de omissão e m(c) para o número de vagas que exigem c, vale m(c)≤25−f(c) em toda coluna. Para P, m≤4 e 25−p≥6. Para S, m≤11 e f(S)≤12. Para as demais, f≤8 pois três frequências pelo menos nove excederiam 25, e m≤14.

Para verificar Hall, tome um subconjunto não vazio J de vagas. Se todas são múltiplas, os p positivos que omitem P aceitam todas elas, pois cada positivo omite somente uma cor, e |J|≤11≤p. Se J contém uma vaga simples de cor c, a interseção das demandas em J é vazia ou igual a {c}. No primeiro caso cada positivo aceita pelo menos uma vaga de J. No segundo, exatamente os f(c) positivos que omitem c estão fora da união de candidatos, e |J|≤m(c)≤25−f(c). Isto prova Hall. Nos dois primeiros regimes, os 2k zeros adicionais são devolvidos às componentes de acordo com os crescimentos kᵢ, acrescentando exatamente 2kᵢ vagas, como na compressão R1620. A colagem R3620 usa indução nas componentes reais.

## p≥20: retirar uma fonte do bloco

Parta do bloco terminal B de sete da árvore, com uma imersão no Paley(7) dos pais. A floresta orientada induzida por B tem uma fonte v. Como não há arcos saindo de B e nenhum vértice de B envia arco para v, B' = B menos v permanece terminal. Restrinja a imersão aos seis vértices e translade-a para que a cor livre seja a coluna dominante P. Os p positivos que omitem P apontam para todos os seis vértices da imagem; os 2k zeros também. O sétimo vértice do Paley hospedeiro fica fora das reservas utilizadas.

Na árvore de ordem 17+k, o complemento de B' tem m=11+k vértices. Sua capacidade total é no máximo 2m−2. Com uma única componente, isso é a definição; com duas ou mais, max(1,2a−2)≤2a−1 para todo a≥1 e a soma dá a cota. Precisamos de no máximo 20+2k vagas e dispomos de p+2k≥20+2k sítios que apontam para B' inteiro. Divida-os em reservas disjuntas e use a indução em cada componente de ordem pelo menos dois (uma vaga basta para uma unitária). Como B' é terminal, toda ligação restante vai da componente exterior para B'. A construção vale para a árvore real em qualquer ordem e não requer transporte de uma troca encontrada na ordem mínima. A obstrução das listas no bloco fixo quando p=25 e as sete cores são exigidas fica absorvida pela cor livre.

## Verificação e alcance

audit.py verifica todas as 136 linhas da R1620, a distribuição de custos e as quatro cotas. Verifica também as desigualdades por histogramas de sete frequências ordenadas de soma 25 e confere o total ponderado pelos tamanhos de órbita. A ordenação apenas verifica contagens: os únicos movimentos do bloco usados na prova são translações e os três multiplicadores de Paley. Reproduzir com Python 3 e o catálogo 621-1620/residuals.tsv. Sumner24132.lean formaliza oito lemas auxiliares, incluindo a remoção de uma fonte, a interseção de demandas com uma vaga simples e a capacidade total de uma floresta. Compilação e inspeção com Lean 4.33.1. A redução dos dados do torneio, a aplicação global de Hall, a colagem e a composição das faixas anteriores constituem prova escrita. Fontes consultadas: quadro oficial R4.H2, blocos terminais R104/R140, perfil mínimo R1620, colagem R3620, R24130–31 e mapa atual. Próxima prioridade: comparar as hipóteses do ramo encerrado com R4.H2 e classificar o complemento, começando por oito ou mais pais e outros cortes.

## Sumner24132.lean

```
import Lean
namespace Sumner24132

theorem minimumUniversal (k : Nat) : 2*(17+k)-2-7-25 = 2*k := by omega

theorem average (f : Fin 7 → Nat)
    (b : f 0+f 1+f 2+f 3+f 4+f 5+f 6 ≤ 100) :
    ∃ i, 11 ≤ 25 - f i := by
  apply Classical.byContradiction
  intro no
  have lb (i : Fin 7) : 15 ≤ f i := by
    have h : ¬ 11 ≤ 25 - f i := fun h => no ⟨i,h⟩
    omega
  have := lb 0
  have := lb 1
  have := lb 2
  have := lb 3
  have := lb 4
  have := lb 5
  have := lb 6
  omega

theorem spare (a b c : Nat) (h : a+b+c ≤ 14) : a≤4 ∨ b≤4 ∨ c≤4 := by omega
theorem stabilize (a b c : Nat) (h : a+b+c ≤ 34) : a≤11 ∨ b≤11 ∨ c≤11 := by omega

/-- A Hall subfamily containing a singleton has either an empty intersection
or precisely that singleton color in its intersection. -/
theorem singleIntersection {V C : Type} (J : V → Prop) (D : V → C → Prop)
    (i : V) (x : C) (hi : J i) (hs : ∀ z, D i z ↔ z=x) (z : C) :
    (∀ j, J j → D j z) ↔ z=x ∧ ∀ j, J j → D j x := by
  constructor
  · intro h
    have eq := (hs z).mp (h i hi)
    exact ⟨eq,eq ▸ h⟩
  · rintro ⟨rfl,h⟩
    exact h

def cap (a : Nat) := max 1 (2*a-2)

private theorem charge (l : List Nat) (hp : ∀ a ∈ l, 0<a) :
    (l.map cap).sum+l.length ≤ 2*l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hp a (by simp)
    have hh := ih (fun a ha => hp a (by simp [ha]))
    simp [cap, Nat.mul_add]
    omega

theorem forestBound (l : List Nat) (hp : ∀ a ∈ l, 0<a) (hm : 2 ≤ l.sum) :
    (l.map cap).sum ≤ 2*l.sum-2 := by
  have h := charge l hp
  cases l with
  | nil => simp at hm
  | cons a t =>
    cases t with
    | nil => simp_all [cap]
             omega
    | cons b t =>
      simp only [List.length_cons] at h
      omega

theorem sixSites (k p : Nat) (h : 20 ≤ p) : 2*(17+k-6)-2 ≤ p+2*k := by omega

theorem removeSource {V : Type} (arc : V → V → Prop) (B : V → Prop) (v : V)
    (terminal : ∀ x y, B x → arc x y → B y)
    (source : ∀ x, B x → ¬ arc x v) :
    ∀ x y, (B x ∧ x ≠ v) → arc x y → (B y ∧ y ≠ v) := by
  intro x y hx e
  exact ⟨terminal x y hx.1 e, fun eq => source x hx.1 (eq ▸ e)⟩

#print axioms removeSource
#print axioms minimumUniversal
#print axioms average
#print axioms spare
#print axioms stabilize
#print axioms singleIntersection
#print axioms forestBound
#print axioms sixSites
end Sumner24132

```

## audit.py

```
"""Verify every residual profile and the constants used by the uniform Hall proof."""
import ast
import csv
from collections import Counter
from pathlib import Path

def profiles():
    path = Path(__file__).resolve().parents[1] / '621-1620/residuals.tsv'
    with path.open() as f:
        for row in csv.DictReader(f,delimiter='\t'):
            if row['t'] != '25':
                continue
            shape = ast.literal_eval(row['(size,ports)'])
            assert row['n']=='17' and ast.literal_eval(row['cost_counts'])==(25,0,0,0)
            assert sum(a for a,d in shape)==10
            weights=[max(1,2*a-2) for a,d in shape]
            W=sum(weights)
            I=sum(w*d for w,(a,d) in zip(weights,shape))
            M=sum(w for w,(a,d) in zip(weights,shape) if d>1)
            H=sum(d for a,d in shape if d>1)
            assert W<=14 and I<=34 and M<=11 and H<=4
            yield int(row['index']),shape,(W,I,M,H)

if __name__=='__main__':
    rows=list(profiles())
    assert len(rows)==len({s for _,s,_ in rows})==len({i for i,_,_ in rows})==136
    print(Counter(tuple(a for a,d in s) for _,s,_ in rows))
    print('capacity histogram:',Counter(t[0] for _,s,t in rows))

def ranked_histograms(total, slots, ceiling):
    if slots==1:
        if total<=ceiling: yield (total,)
        return
    for first in range(min(ceiling,total),-1,-1):
        if (slots-1)*first < total-first: break
        for rest in ranked_histograms(total-first,slots-1,first):
            yield (first,)+rest

def regimes():
    for f in ranked_histograms(25,7,25):
        p,s,t,*_=f
        if p<=11:
            assert 25-p>=14 and 25-100//7>=11
            mode='leve'
        elif p<20:
            assert 25-p>=4 and 25-s>=11 and 25-t>=14 and p>=11
            mode='intermediario'
        else:
            assert p>=2*(17-6)-2
            mode='concentrado'
        yield f,mode

if __name__=='__main__':
    from math import factorial,comb
    total=0
    for f,_ in regimes():
        orbit=factorial(7)
        for count in Counter(f).values(): orbit//=factorial(count)
        total+=orbit
    assert total==comb(31,6)
    print(Counter(r for f,r in regimes()), total)

```
