import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys0 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,true), (6,true), (6,true)]
theorem covered0 : Certified keys0 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys1 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,true), (6,false), (6,true)]
theorem covered1 : Certified keys1 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys2 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,true), (6,false), (6,false)]
theorem covered2 : Certified keys2 := by
  refine ⟨(6,false),Or.inl ?_⟩
  decide +kernel
def keys3 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,true), (5,true), (6,false)]
theorem covered3 : Certified keys3 := by
  refine ⟨(5,true),Or.inl ?_⟩
  decide +kernel
def keys4 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,true), (5,true), (5,true)]
theorem covered4 : Certified keys4 := by
  refine ⟨(5,true),Or.inl ?_⟩
  decide +kernel
def keys5 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,false), (6,false), (6,true)]
theorem covered5 : Certified keys5 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys6 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,false), (6,false), (6,false)]
theorem covered6 : Certified keys6 := by
  refine ⟨(6,false),Or.inl ?_⟩
  decide +kernel
def keys7 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,false), (5,true), (5,true)]
theorem covered7 : Certified keys7 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys8 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,false), (5,false), (5,true)]
theorem covered8 : Certified keys8 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys9 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (5,false), (5,false), (5,false)]
theorem covered9 : Certified keys9 := by
  refine ⟨(5,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
