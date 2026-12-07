import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys110 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,false), (3,true), (3,true)]
theorem covered110 : Certified keys110 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys111 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,false), (3,false), (3,true)]
theorem covered111 : Certified keys111 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys112 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,false), (3,false), (3,false)]
theorem covered112 : Certified keys112 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys113 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (2,true), (3,false), (3,true), (3,true)]
theorem covered113 : Certified keys113 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys114 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (2,true), (3,false), (3,false), (3,true)]
theorem covered114 : Certified keys114 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys115 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (2,true), (3,false), (3,false), (3,false)]
theorem covered115 : Certified keys115 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys116 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (2,true), (2,true), (3,false), (3,false)]
theorem covered116 : Certified keys116 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys117 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,true), (2,true), (2,true), (2,true), (2,true)]
theorem covered117 : Certified keys117 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys118 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,false), (3,false), (3,false), (3,true), (3,true)]
theorem covered118 : Certified keys118 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys119 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,false), (3,false), (3,false), (3,false), (3,true)]
theorem covered119 : Certified keys119 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
