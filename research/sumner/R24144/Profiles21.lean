import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys210 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (2,false), (2,false), (2,false), (2,false), (2,false)]
theorem covered210 : Certified keys210 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys211 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (1,true), (2,false), (2,false), (2,true), (2,true)]
theorem covered211 : Certified keys211 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys212 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (1,true), (2,false), (2,false), (2,false), (2,true)]
theorem covered212 : Certified keys212 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys213 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (1,true), (2,false), (2,false), (2,false), (2,false)]
theorem covered213 : Certified keys213 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys214 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (1,true), (1,true), (2,false), (2,false), (2,false)]
theorem covered214 : Certified keys214 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys215 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered215 : Certified keys215 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys216 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (1,false), (2,false), (2,false), (2,false), (2,true)]
theorem covered216 : Certified keys216 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys217 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,false), (1,false), (2,false), (2,false), (2,false), (2,false)]
theorem covered217 : Certified keys217 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys218 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,true), (1,true), (1,true), (1,true)]
theorem covered218 : Certified keys218 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys219 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,false), (1,true), (1,true), (1,true)]
theorem covered219 : Certified keys219 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
