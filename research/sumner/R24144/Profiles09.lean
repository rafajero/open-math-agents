import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys90 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (2,true), (2,true), (3,false)]
theorem covered90 : Certified keys90 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys91 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (2,true), (2,true), (2,true)]
theorem covered91 : Certified keys91 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys92 : Fin 8 → Fin 6 × Bool := ![(0,true), (1,true), (2,false), (3,false), (4,false), (4,true), (5,false), (5,true)]
theorem covered92 : Certified keys92 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys93 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (4,false), (4,true), (4,true), (4,true)]
theorem covered93 : Certified keys93 := by
  refine ⟨(4,true),Or.inl ?_⟩
  decide +kernel
def keys94 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (4,false), (4,false), (4,true), (4,true)]
theorem covered94 : Certified keys94 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys95 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,true), (4,false), (4,true), (4,true)]
theorem covered95 : Certified keys95 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys96 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,true), (4,false), (4,false), (4,true)]
theorem covered96 : Certified keys96 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys97 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,true), (4,false), (4,false), (4,false)]
theorem covered97 : Certified keys97 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys98 : Fin 8 → Fin 5 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,true), (3,true), (4,false), (4,false)]
theorem covered98 : Certified keys98 := by
  refine ⟨(4,false),Or.inl ?_⟩
  decide +kernel
def keys99 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,true), (3,true), (3,true), (3,true)]
theorem covered99 : Certified keys99 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
