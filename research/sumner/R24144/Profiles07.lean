import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys70 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (4,false), (5,false), (5,false)]
theorem covered70 : Certified keys70 := by
  refine ⟨(2,true),Or.inr ⟨false,3,4,5,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys71 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (4,false), (4,true), (4,true)]
theorem covered71 : Certified keys71 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys72 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (4,false), (4,false), (4,true)]
theorem covered72 : Certified keys72 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys73 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (4,false), (4,false), (4,false)]
theorem covered73 : Certified keys73 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys74 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,true), (4,false), (4,true)]
theorem covered74 : Certified keys74 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys75 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,true), (4,false), (4,false)]
theorem covered75 : Certified keys75 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys76 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,true), (3,true), (3,true)]
theorem covered76 : Certified keys76 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys77 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,false), (4,false), (4,false)]
theorem covered77 : Certified keys77 := by
  refine ⟨(3,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys78 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,false), (3,true), (3,true)]
theorem covered78 : Certified keys78 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys79 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,false), (3,false), (3,true)]
theorem covered79 : Certified keys79 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
