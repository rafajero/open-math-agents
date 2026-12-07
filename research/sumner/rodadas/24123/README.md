# Sumner R4.H2 · R24123

Sob as hipóteses indutivas de R4.H2 e do ramo de três sumidouros, sete pais cobrindo pares, Paley(7) e corte 25, considere o subcaso t=19 em ordem 14 em que sete folhas fontes exteriores apontam para sete destinos distintos no bloco. O núcleo é uma árvore orientada conexa com três sumidouros, imersível em Paley(7). O catálogo R103 fornece 102 núcleos. A busca testa os 3432 subconjuntos de sete vértices de cada árvore, exclui os que têm arco de saída e exige uma bijeção do bloco em Paley(7) preservando os arcos. Nos 19 núcleos em que a troca simples de R24122 falhou, o corte mínimo é 2 em 12, 3 em seis e 4 em um.

Seja h o número de destinos distintos na fronteira do bloco escolhido e W a soma, sobre as componentes exteriores de ordem a, de max(1,2a−2). Cada uma das 25 incidências de omissão atinge uma das cores exigidas em exatamente h das sete translações da imersão em Z/7. Assim, a soma das contagens de sítios incompatíveis é no máximo 25h. Escolha a translação com menos sítios incompatíveis. Sobram pelo menos 19−⌊25h/7⌋ sítios simultaneamente compatíveis com todas as demandas. Quando há pelo menos W, ordene os sítios por índice e distribua os primeiros W em grupos disjuntos das capacidades prescritas. Isso fornece o emparelhamento para qualquer distribuição concreta de custos. A colagem usa a indução nas componentes como em R3620. Entre os 102 certificados há 68 com (h,W)=(2,11), 15 com (3,9), 13 com (2,9), três com (1,11), dois com (3,7) e um com (2,7). Um certificado de Hall usa corte cinco mesmo existindo corte quatro. Os sete vetores de custos ficam cobertos neste subcaso.

Levantamento condicional: se um bloco terminal com a mesma imersão conserva os destinos de fronteira e a capacidade cresce em no máximo 2k, acrescentar 2k sítios universais mantém a reserva. A mesma conclusão segue com orçamento de omissões ainda ≤25 sobre 19+2k sítios pela mesma média. O perfil original de sete componentes unitárias força ordem 14; a compressão R1620 nunca transforma componente maior em unitária. A ampliação a outras estruturas exige provar a existência do bloco com as cotas apropriadas. Próxima questão: destinos repetidos e demais estruturas de t=19. Verificação finita e argumento escrito, com lema aritmético auxiliar compilado em Lean 4.33.1. O enunciado completo segue pendente.

## Reproduzir a seleção dos blocos que satisfazem Hall

```python
import itertools as it, sqlite3,json
from pathlib import Path
from collections import Counter
catalog=[('0>1 0>2 0>3 1>4 2>5 3>6', False), ('0>1 0>2 0>3 1>4 2>5 4>6', False), ('0>1 0>2 0>3 1>4 2>5 6>0', True), ('0>1 0>2 0>3 1>4 2>5 6>1', True), ('0>1 0>2 0>3 1>4 2>5 6>3', True), ('0>1 0>2 0>3 1>4 2>5 6>4', True), ('0>1 0>2 0>3 1>4 4>5 5>6', False), ('0>1 0>2 0>3 1>4 4>5 6>0', True), ('0>1 0>2 0>3 1>4 4>5 6>1', True), ('0>1 0>2 0>3 1>4 4>5 6>2', True), ('0>1 0>2 0>3 1>4 4>5 6>4', True), ('0>1 0>2 0>3 1>4 5>0 6>0', True), ('0>1 0>2 0>3 1>4 5>0 6>1', True), ('0>1 0>2 0>3 1>4 5>0 6>2', True), ('0>1 0>2 0>3 1>4 5>0 6>4', True), ('0>1 0>2 0>3 1>4 5>0 6>5', True), ('0>1 0>2 0>3 1>4 5>1 6>2', True), ('0>1 0>2 0>3 1>4 5>1 6>4', True), ('0>1 0>2 0>3 1>4 5>1 6>5', True), ('0>1 0>2 0>3 1>4 5>2 6>4', True), ('0>1 0>2 0>3 1>4 5>2 6>5', True), ('0>1 0>2 0>3 1>4 5>4 6>5', True), ('0>1 0>2 0>3 4>0 5>0 6>0', True), ('0>1 0>2 0>3 4>0 5>0 6>1', True), ('0>1 0>2 0>3 4>0 5>0 6>4', True), ('0>1 0>2 0>3 4>0 5>1 6>2', True), ('0>1 0>2 0>3 4>0 5>1 6>4', True), ('0>1 0>2 0>3 4>0 5>1 6>5', True), ('0>1 0>2 0>3 4>0 5>4 6>5', True), ('0>1 0>2 0>3 4>1 5>2 6>3', True), ('0>1 0>2 0>3 4>1 5>2 6>4', True), ('0>1 0>2 0>3 4>1 5>4 6>5', True), ('0>1 0>2 1>3 1>4 2>5 3>6', False), ('0>1 0>2 1>3 1>4 2>5 5>6', False), ('0>1 0>2 1>3 1>4 2>5 6>0', True), ('0>1 0>2 1>3 1>4 2>5 6>1', True), ('0>1 0>2 1>3 1>4 2>5 6>2', True), ('0>1 0>2 1>3 1>4 2>5 6>3', True), ('0>1 0>2 1>3 1>4 2>5 6>5', True), ('0>1 0>2 1>3 1>4 3>5 4>6', False), ('0>1 0>2 1>3 1>4 3>5 5>6', False), ('0>1 0>2 1>3 1>4 3>5 6>0', True), ('0>1 0>2 1>3 1>4 3>5 6>1', True), ('0>1 0>2 1>3 1>4 3>5 6>2', True), ('0>1 0>2 1>3 1>4 3>5 6>3', True), ('0>1 0>2 1>3 1>4 3>5 6>4', True), ('0>1 0>2 1>3 1>4 3>5 6>5', True), ('0>1 0>2 1>3 1>4 5>0 6>0', True), ('0>1 0>2 1>3 1>4 5>0 6>1', True), ('0>1 0>2 1>3 1>4 5>0 6>2', True), ('0>1 0>2 1>3 1>4 5>0 6>3', True), ('0>1 0>2 1>3 1>4 5>0 6>5', True), ('0>1 0>2 1>3 1>4 5>1 6>1', True), ('0>1 0>2 1>3 1>4 5>1 6>2', True), ('0>1 0>2 1>3 1>4 5>1 6>3', True), ('0>1 0>2 1>3 1>4 5>1 6>5', True), ('0>1 0>2 1>3 1>4 5>2 6>3', True), ('0>1 0>2 1>3 1>4 5>2 6>5', True), ('0>1 0>2 1>3 1>4 5>3 6>3', True), ('0>1 0>2 1>3 1>4 5>3 6>4', True), ('0>1 0>2 1>3 1>4 5>3 6>5', True), ('0>1 0>2 1>3 2>4 3>5 3>6', False), ('0>1 0>2 1>3 2>4 5>1 5>6', False), ('0>1 0>2 1>3 2>4 5>3 5>6', False), ('0>1 0>2 1>3 3>4 3>5 4>6', False), ('0>1 0>2 1>3 3>4 3>5 6>0', True), ('0>1 0>2 1>3 3>4 3>5 6>1', True), ('0>1 0>2 1>3 3>4 3>5 6>2', True), ('0>1 0>2 1>3 3>4 3>5 6>3', True), ('0>1 0>2 1>3 3>4 3>5 6>4', True), ('0>1 0>2 1>3 3>4 4>5 4>6', False), ('0>1 0>2 1>3 3>4 5>1 5>6', False), ('0>1 0>2 1>3 3>4 5>2 5>6', False), ('0>1 0>2 1>3 3>4 5>3 5>6', False), ('0>1 0>2 1>3 3>4 5>4 5>6', False), ('0>1 0>2 1>3 4>0 5>1 5>6', True), ('0>1 0>2 1>3 4>0 5>2 5>6', True), ('0>1 0>2 1>3 4>0 5>3 5>6', True), ('0>1 0>2 1>3 4>1 4>5 6>1', True), ('0>1 0>2 1>3 4>1 4>5 6>2', True), ('0>1 0>2 1>3 4>1 4>5 6>3', True), ('0>1 0>2 1>3 4>1 5>2 5>6', True), ('0>1 0>2 1>3 4>1 5>3 5>6', True), ('0>1 0>2 1>3 4>2 4>5 5>6', False), ('0>1 0>2 1>3 4>2 4>5 6>2', True), ('0>1 0>2 1>3 4>2 4>5 6>3', True), ('0>1 0>2 1>3 4>2 4>5 6>4', True), ('0>1 0>2 1>3 4>2 4>5 6>5', True), ('0>1 0>2 1>3 4>2 5>3 5>6', True), ('0>1 0>2 1>3 4>2 5>4 5>6', False), ('0>1 0>2 1>3 4>3 4>5 6>3', True), ('0>1 0>2 1>3 4>3 4>5 6>4', True), ('0>1 0>2 1>3 4>3 4>5 6>5', True), ('0>1 0>2 1>3 4>3 5>4 5>6', False), ('0>1 0>2 3>0 4>0 5>1 5>6', True), ('0>1 0>2 3>0 4>1 4>5 6>1', True), ('0>1 0>2 3>0 4>1 4>5 6>2', True), ('0>1 0>2 3>0 4>1 4>5 6>3', True), ('0>1 0>2 3>0 4>1 4>5 6>4', True), ('0>1 0>2 3>0 4>1 4>5 6>5', True), ('0>1 0>2 3>1 3>4 5>1 6>2', True), ('0>1 0>2 3>1 3>4 5>2 6>5', True)]
P=list(it.permutations(range(7)))
masks={(i,j):sum(1<<k for k,p in enumerate(P) if (p[j]-p[i])%7 in (1,2,4)) for i,j in it.permutations(range(7),2)}
out=[]
for z,prior in catalog:
 E=[tuple(map(int,e.split('>'))) for e in z.split()]+[(i+7,i) for i in range(7)]
 best=None
 for B in it.combinations(range(14),7):
  if any(x in B and y not in B for x,y in E):continue
  cut=[(x,y) for x,y in E if x not in B and y in B]
  if len(cut)>6:continue
  mask=(1<<5040)-1
  for x,y in E:
   if x in B:mask &= masks[B.index(x),B.index(y)]
  if not mask:continue
  sets=[{v} for v in range(14) if v not in B]
  for x,y in E:
   if x not in B and y not in B:
    a,b=[next(s for s in sets if v in s) for v in (x,y)];sets.remove(b);a.update(b)
  demands=[(max(1,2*len(s)-2),sorted({B.index(y) for x,y in cut if x in s})) for s in sets]
  h=len({y for x,y in cut}); W=sum(w for w,_ in demands)
  if W>19-(25*h//7):continue
  rec=(len(cut),sum(i for i,_ in demands),B,P[(mask&-mask).bit_length()-1],demands)
  if best is None or rec<best:best=rec
 out.append((z,bool(prior),best))
Path('hall.json').write_text(json.dumps(out))
print(sum(b is None for z,p,b in out if b));print(Counter((p,b[0],b[1],tuple(sorted((w,len(d)) for w,d in b[4]))) for z,p,b in out if b))

```

```lean
import Lean
namespace Sumner24123

private theorem lower_sum (l : List Nat) (q : Nat) (h : ∀ x ∈ l, q ≤ x) :
    l.length * q ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp [Nat.succ_mul] at *
    omega

/-- Bad-site counts over the seven translations, including extra universal sites. -/
theorem reserve (bad : List Nat) (h W k : Nat) (seven : bad.length = 7)
    (budget : bad.sum ≤ 25*h) (capacity : W + 25*h/7 ≤ 19) :
    ∃ b ∈ bad, W + 2*k + b ≤ 19 + 2*k := by
  apply Classical.byContradiction
  intro no
  have allbad : ∀ x ∈ bad, 25*h/7+1 ≤ x := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact no ⟨x,hx,by omega⟩
  have bound := lower_sum bad _ allbad
  rw [seven] at bound
  omega
#print axioms reserve
end Sumner24123

```
