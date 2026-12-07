import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys250 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered250 : Certified keys250 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys251 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,false), (2,false), (2,false), (2,true), (2,true)]
theorem covered251 : Certified keys251 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys252 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,true), (2,false), (2,false), (2,true)]
theorem covered252 : Certified keys252 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys253 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,true), (2,false), (2,false), (2,false)]
theorem covered253 : Certified keys253 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys254 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,true), (1,true), (1,true), (1,true)]
theorem covered254 : Certified keys254 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys255 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,false), (1,true), (1,true), (1,true)]
theorem covered255 : Certified keys255 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys256 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,false), (1,false), (1,true), (1,true)]
theorem covered256 : Certified keys256 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys257 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,false), (1,false), (1,false), (1,true)]
theorem covered257 : Certified keys257 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys258 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,false), (1,false), (1,false), (1,false)]
theorem covered258 : Certified keys258 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys259 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (0,true), (1,true), (1,true), (1,true), (2,false), (2,true)]
theorem covered259 : Certified keys259 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
