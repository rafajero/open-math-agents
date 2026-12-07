import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys190 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (3,false), (3,false), (3,true)]
theorem covered190 : Certified keys190 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys191 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (3,false), (3,false), (3,false)]
theorem covered191 : Certified keys191 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys192 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (2,true), (2,true), (2,true)]
theorem covered192 : Certified keys192 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys193 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (2,false), (2,true), (2,true)]
theorem covered193 : Certified keys193 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys194 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (2,false), (2,false), (2,true)]
theorem covered194 : Certified keys194 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys195 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,false), (2,false), (2,false), (2,false)]
theorem covered195 : Certified keys195 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys196 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (2,false), (2,true), (2,true), (2,true)]
theorem covered196 : Certified keys196 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys197 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,true), (1,true), (2,false), (2,false), (3,false), (3,false)]
theorem covered197 : Certified keys197 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys198 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (2,false), (2,false), (2,true), (2,true)]
theorem covered198 : Certified keys198 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys199 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (1,true), (2,false), (2,false), (2,false), (2,true)]
theorem covered199 : Certified keys199 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
