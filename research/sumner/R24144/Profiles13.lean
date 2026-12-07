import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys130 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,true), (3,true), (3,true)]
theorem covered130 : Certified keys130 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys131 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,false), (4,false), (4,true)]
theorem covered131 : Certified keys131 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys132 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,false), (4,false), (4,false)]
theorem covered132 : Certified keys132 := by
  refine ⟨(4,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys133 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,false), (3,true), (3,true)]
theorem covered133 : Certified keys133 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys134 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,false), (3,false), (3,true)]
theorem covered134 : Certified keys134 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys135 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (3,false), (3,false), (3,false)]
theorem covered135 : Certified keys135 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys136 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (2,true), (3,false), (3,true)]
theorem covered136 : Certified keys136 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys137 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (2,true), (3,false), (3,false)]
theorem covered137 : Certified keys137 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys138 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (2,true), (2,true), (3,false)]
theorem covered138 : Certified keys138 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys139 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,true), (2,true), (2,true), (2,true), (2,true)]
theorem covered139 : Certified keys139 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
