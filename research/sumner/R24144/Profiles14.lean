import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys140 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,true), (4,false), (4,true)]
theorem covered140 : Certified keys140 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys141 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,true), (4,false), (4,false)]
theorem covered141 : Certified keys141 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys142 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,true), (3,true), (3,true)]
theorem covered142 : Certified keys142 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys143 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,false), (3,true), (3,true)]
theorem covered143 : Certified keys143 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys144 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,false), (3,false), (3,true)]
theorem covered144 : Certified keys144 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys145 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (3,false), (3,false), (3,false), (3,false)]
theorem covered145 : Certified keys145 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys146 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,true), (3,false), (3,true), (3,true)]
theorem covered146 : Certified keys146 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys147 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,true), (3,false), (3,false), (3,true)]
theorem covered147 : Certified keys147 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys148 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,true), (3,false), (3,false), (3,false)]
theorem covered148 : Certified keys148 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys149 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,true), (2,true), (3,false), (3,false)]
theorem covered149 : Certified keys149 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
