import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys10 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (4,true), (5,true), (5,true)]
theorem covered10 : Certified keys10 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def keys11 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (4,true), (5,false), (6,false)]
theorem covered11 : Certified keys11 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def keys12 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (4,true), (5,false), (5,true)]
theorem covered12 : Certified keys12 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys13 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (4,true), (5,false), (5,false)]
theorem covered13 : Certified keys13 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def keys14 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (4,true), (4,true), (5,false)]
theorem covered14 : Certified keys14 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def keys15 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,true), (4,true), (4,true), (4,true)]
theorem covered15 : Certified keys15 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def keys16 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (5,false), (6,false), (6,true)]
theorem covered16 : Certified keys16 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys17 : Fin 8 → Fin 7 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (5,false), (6,false), (6,false)]
theorem covered17 : Certified keys17 := by
  refine ⟨(6,false),Or.inl ?_⟩
  decide +kernel
def keys18 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (5,false), (5,true), (5,true)]
theorem covered18 : Certified keys18 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys19 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,true), (3,true), (4,false), (5,false), (5,false), (5,true)]
theorem covered19 : Certified keys19 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
