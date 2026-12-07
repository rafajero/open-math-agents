import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys290 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (1,false), (1,false), (1,false), (1,false), (1,true)]
theorem covered290 : Certified keys290 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys291 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (0,true), (1,false), (1,true), (1,true), (1,true)]
theorem covered291 : Certified keys291 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys292 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (0,true), (1,false), (1,false), (1,true), (1,true)]
theorem covered292 : Certified keys292 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys293 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (0,true), (1,false), (1,false), (1,false), (1,true)]
theorem covered293 : Certified keys293 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys294 : Fin 8 → Fin 1 × Bool := ![(0,false), (0,true), (0,true), (0,true), (0,true), (0,true), (0,true), (0,true)]
theorem covered294 : Certified keys294 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys295 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,false), (0,true), (0,true), (1,false), (1,false), (1,true), (1,true)]
theorem covered295 : Certified keys295 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def keys296 : Fin 8 → Fin 1 × Bool := ![(0,false), (0,false), (0,true), (0,true), (0,true), (0,true), (0,true), (0,true)]
theorem covered296 : Certified keys296 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys297 : Fin 8 → Fin 1 × Bool := ![(0,false), (0,false), (0,false), (0,true), (0,true), (0,true), (0,true), (0,true)]
theorem covered297 : Certified keys297 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys298 : Fin 8 → Fin 1 × Bool := ![(0,false), (0,false), (0,false), (0,false), (0,true), (0,true), (0,true), (0,true)]
theorem covered298 : Certified keys298 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
