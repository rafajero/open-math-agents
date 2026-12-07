import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys50 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,false), (4,false), (4,true)]
theorem covered50 : Certified keys50 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys51 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (4,false), (4,false), (4,false), (4,false)]
theorem covered51 : Certified keys51 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys52 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,true), (4,false), (4,true), (4,true)]
theorem covered52 : Certified keys52 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys53 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,true), (4,false), (4,false), (4,true)]
theorem covered53 : Certified keys53 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys54 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,true), (4,false), (4,false), (4,false)]
theorem covered54 : Certified keys54 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys55 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,true), (3,true), (4,false), (4,false)]
theorem covered55 : Certified keys55 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys56 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,true), (3,true), (3,true), (3,true)]
theorem covered56 : Certified keys56 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def keys57 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (4,false), (4,false), (4,true)]
theorem covered57 : Certified keys57 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys58 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (4,false), (4,false), (4,false)]
theorem covered58 : Certified keys58 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys59 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (3,true), (3,true), (3,true)]
theorem covered59 : Certified keys59 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
