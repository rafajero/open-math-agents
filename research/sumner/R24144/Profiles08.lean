import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys80 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,false), (3,false), (3,false)]
theorem covered80 : Certified keys80 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys81 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (3,true), (3,true), (3,true)]
theorem covered81 : Certified keys81 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys82 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (3,false), (4,false), (4,true)]
theorem covered82 : Certified keys82 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys83 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (3,false), (4,false), (4,false)]
theorem covered83 : Certified keys83 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys84 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (3,false), (3,true), (3,true)]
theorem covered84 : Certified keys84 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys85 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (3,false), (3,false), (3,true)]
theorem covered85 : Certified keys85 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys86 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (3,false), (3,false), (3,false)]
theorem covered86 : Certified keys86 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys87 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (2,true), (3,false), (4,false)]
theorem covered87 : Certified keys87 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys88 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (2,true), (3,false), (3,true)]
theorem covered88 : Certified keys88 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys89 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (2,true), (3,false), (3,false)]
theorem covered89 : Certified keys89 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
