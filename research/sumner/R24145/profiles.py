"""Sete folhas: certificados combinatórios de âncora após R24143.

Uso: python triagem_oito.py [arquivo.json]
Cada posição no perfil é um pai com suas contagens de folhas nos dois sinais.
Os certificados não dependem da numeração dos pais nem de qual sinal é saída.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys


def partitions(total, lower=1):
    if not total:
        yield ()
    for first in range(lower, total + 1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def profiles():
    seen = set()
    for weights in partitions(7):
        for outgoing in product(*(range(w + 1) for w in weights)):
            signed = tuple(zip(outgoing, (w - a for w, a in zip(weights, outgoing))))
            direct = tuple(sorted(signed))
            reverse = tuple(sorted((b, a) for a, b in signed))
            seen.add(min(direct, reverse))
    return sorted(seen)


def classify(profile):
    if len(profile) == 7:
        return 'distintos', {}
    groups = [(p, b) for p, counts in enumerate(profile) for b in (0, 1) if counts[b]]
    mixed = sum(min(counts) for counts in profile)
    for p, b in groups:
        omissions = profile[p][b] + mixed - min(profile[p])
        if omissions >= 4:
            return 'omissoes', {'ancora': [p, b], 'omissoes_minimas': omissions}

    # Testemunhas necessárias, com todas as multiplicidades possíveis por grupo.
    candidates = []
    for counts in product(*(range(profile[p][b] + 1) for p, b in groups)):
        omitted = 7 - sum(counts)
        if omitted > 3:
            continue
        support = frozenset(group for group, count in zip(groups, counts) if count)
        if len({p for p, b in support}) != len(support):
            continue
        if any(sum(sign == b for _, sign in support) > 2 * (3 - omitted) + 1 for b in (0, 1)):
            continue
        candidates.append((omitted, support))

    by_anchor = {g: [(d, s) for d, s in candidates if g not in s] for g in groups}
    for g, witnesses in by_anchor.items():
        if not witnesses:
            return 'cotas', {'ancora': g}
    for g, witnesses in by_anchor.items():
        if any(d != 2 for d, _ in witnesses):
            continue
        common = frozenset.intersection(*(s for _, s in witnesses))
        for b in (0, 1):
            parents = sorted(p for p, sign in common if sign == b)
            if len(parents) >= 3:
                return 'trio', {'ancora': g, 'sinal_do_trio': b, 'pais_do_trio': parents[:3]}
    return 'residual', {'omissoes_por_ancora': [
        [g, sorted({d for d, _ in witnesses})] for g, witnesses in by_anchor.items()]}


def audit():
    rows = []
    for profile in profiles():
        category, certificate = classify(profile)
        rows.append({'perfil': profile, 'classe': category, 'certificado': certificate})
    return rows


if __name__ == '__main__':
    rows = audit()
    counts = Counter(r['classe'] for r in rows)
    print(dict(counts))
    print([r['perfil'] for r in rows if r['classe'] == 'residual'])
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(json.dumps(rows, ensure_ascii=False, indent=1))
