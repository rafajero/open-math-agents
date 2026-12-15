# Provenance of Erdos548.lean

The source is [Erdos548_192usd_21h.lean](https://github.com/tadamcz/erdos548/blob/4d1fc53e731c1bf68538543c47634ee761459ee9/Erdos548/Resolutions/Erdos548_192usd_21h.lean), Git blob 393c2e60a872d00f4a9df6b40fbb2a518eff18dc. [Apache License 2.0](ES-LICENSE) applies to that proof. Upstream notice follows.

```text
Erdős problem #548 (Erdős–Sós conjecture): proof
Copyright 2026 Tom Adamczewski / Epoch AI

The formal statement was given to the AI system by the FrontierMath Erdős benchmark of Tom Adamczewski and
Thomas F. Bloom (LeanOpenProblems,
https://github.com/epoch-research/LeanOpenProblems, commit 77882c437ca1dfefab3b27fa00f1d29788100311), Epoch AI, MIT License.
The Lean proofs were produced by a pre-release version of GPT-6 Astra (OpenAI) running in that benchmark.
```

## Changes by @rafajero with Codex, LKS-16

Adapted to Lean / Mathlib 4.33.1. Replaced the umbrella import with the specific imports used, made the identity natural-number cast explicit, introduced the symmetry instance constructor, used the current bridge equivalence and tree fields, and added attribution. The theorem statements and counting argument are preserved. We apply the internal sharp bound `Erdos548.tree_free_edge_bound` to the nonleaf tree, so the parity of the edge threshold causes no loss. Both it and `Erdos548.erdos_548` are attributed to the source above.

## Statement license

[LeanOpenProblems license and third-party notices](https://github.com/epoch-research/LeanOpenProblems/blob/77882c437ca1dfefab3b27fa00f1d29788100311/LICENSE) follow. The Apache text referred to there is also in ES-LICENSE.

```text
MIT License

Copyright (c) 2026 Epoch AI

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

==============================================================================
Third-Party Software Notices
==============================================================================

This project contains third-party software components.

1. Formal Conjectures
   Source: https://github.com/google-deepmind/formal-conjectures
   Location: apn/data/{erdos,fc100open,oeis}
   Copyright: Copyright 2026 The Formal Conjectures Authors.
   License: Apache License, Version 2.0 (text included in ES-LICENSE)

   Modifications: Filtered to certain problem subsets
```
