"""Prepare a namespaced local copy of Left to Solve PR 207820.

Usage: python3 prepare_anti.py statement.lean proof.lean > AntiSource.lean
Inputs come from lefttosolve2/open-math-agents at
6700515170296852cd12d780c2e82eec40926f6a, respectively from
statements/ and proofs/ under the name opg-antidirected-trees-in-digraphs.lean.
Author of the external formalization: @ChimdinduDenalexOrakwue.
"""
import hashlib
import sys
from pathlib import Path


def read(path, digest):
    raw = Path(path).read_bytes().replace(b'\r\n', b'\n').rstrip() + b'\n'
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("source mismatch for " + path)
    return raw.decode()


def render(statement, proof):
    # Keep the statement type as a proposition, without importing a placeholder proof.
    body = statement.split('\n', 1)[1].replace('theorem main : ', 'abbrev DensityStatement : Prop := ')
    body = body.replace(' := by\n  sorry\n', '\n')
    # Various OMA solutions use the same name. Rename only the exported theorem.
    src = proof.split('\n', 1)[1].replace('theorem OMA.solution :', 'theorem BurrP1.External.anti :')
    src = src.replace('type_of% @OMA.S_opg_antidirected_trees_in_digraphs.main',
                      'OMA.S_opg_antidirected_trees_in_digraphs.DensityStatement')
    assert 'sorry' not in body + src
    print('''import OMAStatements.S_opg_oriented_trees_in_n_chromatic_digraphs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.LinearCombination
-- External proof by @ChimdinduDenalexOrakwue, Left to Solve PR #207820.''')
    print(body)
    print(src)
    print('#print axioms BurrP1.External.anti')


if __name__ == '__main__':
    render(read(sys.argv[1], '41a8c763c01a8176234994560ba1ad2df6a2f29dfe10bd1519c4c1eb41bda340'),
           read(sys.argv[2], '638ab894622ef56af47ec5bd4af1b4fb0f6e95dce30566eadf5ddc159bb76ccb'))
