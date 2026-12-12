"""Reclassify the 304 R24300 residual profiles by two sufficient criteria."""
import json
from collections import Counter
from pathlib import Path
import sys


def classify(row):
    arms = [row["x"]] * 2 + [row["y"]] * 3
    ordered = sorted(arms, key=lambda arm: (arm[0], arm[2]))
    suffix_balances = [
        sum(d - 2 * q for d, p, q in ordered[i:])
        for i in range(1, len(ordered) + 1)
    ]
    return {
        "key": row["key"],
        "n": row["n"],
        "x": row["x"],
        "y": row["y"],
        "terminal_ih": any(d >= 2 and p >= q for d, p, q in arms),
        "ordered_suffix": max(suffix_balances) <= 0,
        "suffix_balances": suffix_balances,
    }


if __name__ == "__main__":
    counts = Counter()
    for line in Path(sys.argv[1]).read_text().splitlines():
        row = json.loads(line)
        if row["tests"]:
            continue
        result = classify(row)
        terminal = result["terminal_ih"]
        suffix = result["ordered_suffix"]
        counts[terminal, suffix] += 1
        print(json.dumps(result))
    assert sum(counts.values()) == 304
    assert sum(count for (terminal, _), count in counts.items() if terminal) == 303
    assert counts[False, True] == 1
    assert counts[False, False] == 0
    print(dict(counts), file=sys.stderr)
