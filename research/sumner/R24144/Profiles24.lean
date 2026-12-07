import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys240 : Fin 8 → Fin 4 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,true)]
theorem covered240 : Certified keys240 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys241 : Fin 8 → Fin 4 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,false)]
theorem covered241 : Certified keys241 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys242 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,true), (2,true), (2,true)]
theorem covered242 : Certified keys242 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys243 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,false), (2,true), (2,true)]
theorem covered243 : Certified keys243 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys244 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,false), (2,false), (2,true)]
theorem covered244 : Certified keys244 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys245 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,false), (2,false), (2,false)]
theorem covered245 : Certified keys245 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys246 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (1,true), (2,false), (2,true), (2,true)]
theorem covered246 : Certified keys246 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys247 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (1,true), (2,false), (2,false), (2,true)]
theorem covered247 : Certified keys247 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys248 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (1,true), (2,false), (2,false), (2,false)]
theorem covered248 : Certified keys248 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys249 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (1,true), (1,true), (2,false), (2,false)]
theorem covered249 : Certified keys249 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
