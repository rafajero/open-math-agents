import SixPairBridge
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def p0r0 : Fin 6 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (4,false)]
theorem forced_p0r0 : ∀ S, Obstruction p0r0 (2,true) S →
    S.card≤4 ∧ (0,true)∈S.image p0r0 ∧ (1,true)∈S.image p0r0 := by decide +kernel
def p0r1 : Fin 6 → Fin 5 × Bool := ![(0,false), (1,false), (2,false), (2,false), (3,true), (4,true)]
theorem forced_p0r1 : ∀ S, Obstruction p0r1 (2,false) S →
    S.card≤4 ∧ (0,false)∈S.image p0r1 ∧ (1,false)∈S.image p0r1 := by decide +kernel
def p4r0 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (2,false), (2,false), (2,true), (2,true)]
theorem forced_p4r0 : ∀ S, Obstruction p4r0 (0,true) S →
    S.card≤3 ∧ (1,false)∈S.image p4r0 ∧ (2,true)∈S.image p4r0 := by decide +kernel
def p4r1 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (2,true), (2,true), (2,false), (2,false)]
theorem forced_p4r1 : ∀ S, Obstruction p4r1 (0,false) S →
    S.card≤3 ∧ (1,true)∈S.image p4r1 ∧ (2,false)∈S.image p4r1 := by decide +kernel
def p5r0 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (2,true)]
theorem forced_p5r0 : ∀ S, Obstruction p5r0 (1,false) S →
    S.card≤3 ∧ (0,true)∈S.image p5r0 ∧ (2,false)∈S.image p5r0 := by decide +kernel
def p5r1 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,true), (1,true), (2,true), (2,true), (2,false)]
theorem forced_p5r1 : ∀ S, Obstruction p5r1 (1,true) S →
    S.card≤3 ∧ (0,false)∈S.image p5r1 ∧ (2,true)∈S.image p5r1 := by decide +kernel
def p6r0 : Fin 6 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,true), (2,true)]
theorem forced_p6r0 : ∀ S, Obstruction p6r0 (0,true) S →
    S.card≤4 ∧ (1,true)∈S.image p6r0 ∧ (2,true)∈S.image p6r0 := by decide +kernel
def p6r1 : Fin 6 → Fin 3 × Bool := ![(0,false), (0,false), (1,false), (1,false), (2,false), (2,false)]
theorem forced_p6r1 : ∀ S, Obstruction p6r1 (0,false) S →
    S.card≤4 ∧ (1,false)∈S.image p6r1 ∧ (2,false)∈S.image p6r1 := by decide +kernel
def p7r0 : Fin 6 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,true)]
theorem forced_p7r0 : ∀ S, Obstruction p7r0 (0,true) S →
    S.card≤3 ∧ (1,true)∈S.image p7r0 ∧ (2,false)∈S.image p7r0 := by decide +kernel
def p7r1 : Fin 6 → Fin 3 × Bool := ![(0,false), (0,false), (1,false), (1,false), (2,true), (2,false)]
theorem forced_p7r1 : ∀ S, Obstruction p7r1 (0,false) S →
    S.card≤3 ∧ (1,false)∈S.image p7r1 ∧ (2,true)∈S.image p7r1 := by decide +kernel
def p8r0 : Fin 6 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,false)]
theorem forced_p8r0 : ∀ S, Obstruction p8r0 (2,false) S →
    S.card≤4 ∧ (0,true)∈S.image p8r0 ∧ (1,true)∈S.image p8r0 := by decide +kernel
def p8r1 : Fin 6 → Fin 3 × Bool := ![(0,false), (0,false), (1,false), (1,false), (2,true), (2,true)]
theorem forced_p8r1 : ∀ S, Obstruction p8r1 (2,true) S →
    S.card≤4 ∧ (0,false)∈S.image p8r1 ∧ (1,false)∈S.image p8r1 := by decide +kernel
def p9r0 : Fin 6 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,false)]
theorem forced_p9r0 : ∀ S, Obstruction p9r0 (0,true) S →
    S.card≤3 ∧ (1,true)∈S.image p9r0 ∧ (2,false)∈S.image p9r0 := by decide +kernel
def p9r1 : Fin 6 → Fin 3 × Bool := ![(0,false), (0,false), (1,true), (1,false), (2,true), (2,true)]
theorem forced_p9r1 : ∀ S, Obstruction p9r1 (0,false) S →
    S.card≤3 ∧ (1,false)∈S.image p9r1 ∧ (2,true)∈S.image p9r1 := by decide +kernel
def p10r0 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,false), (1,true), (1,true)]
theorem forced_p10r0 : ∀ S, Obstruction p10r0 (0,false) S →
    S.card≤3 ∧ (0,true)∈S.image p10r0 ∧ (1,false)∈S.image p10r0 := by decide +kernel
def p10r1 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,false), (1,true), (1,true), (1,false), (1,false)]
theorem forced_p10r1 : ∀ S, Obstruction p10r1 (0,true) S →
    S.card≤3 ∧ (0,false)∈S.image p10r1 ∧ (1,true)∈S.image p10r1 := by decide +kernel
def p11r0 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (1,false), (1,true), (1,true)]
theorem forced_p11r0 : ∀ S, Obstruction p11r0 (0,true) S →
    S.card≤3 ∧ (0,false)∈S.image p11r0 ∧ (1,true)∈S.image p11r0 := by decide +kernel
def p11r1 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,false), (0,false), (1,true), (1,false), (1,false)]
theorem forced_p11r1 : ∀ S, Obstruction p11r1 (0,false) S →
    S.card≤3 ∧ (0,true)∈S.image p11r1 ∧ (1,false)∈S.image p11r1 := by decide +kernel
end Sumner.SixAudit
