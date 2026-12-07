import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys100 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (4,false), (4,false), (4,true)]
theorem covered100 : Certified keys100 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys101 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (4,false), (4,false), (4,false)]
theorem covered101 : Certified keys101 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys102 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (3,true), (3,true), (3,true)]
theorem covered102 : Certified keys102 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys103 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (3,false), (3,true), (3,true)]
theorem covered103 : Certified keys103 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys104 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (3,false), (3,false), (3,true)]
theorem covered104 : Certified keys104 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys105 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (3,false), (3,false), (3,false)]
theorem covered105 : Certified keys105 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys106 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,true), (4,false), (4,true)]
theorem covered106 : Certified keys106 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys107 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,true), (4,false), (4,false)]
theorem covered107 : Certified keys107 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys108 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,true), (3,true), (3,true)]
theorem covered108 : Certified keys108 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys109 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,false), (4,false), (4,false)]
theorem covered109 : Certified keys109 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
