import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys180 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (2,false), (2,true), (2,true), (3,false), (3,true), (3,true)]
theorem covered180 : Certified keys180 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys181 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (2,false), (2,true), (2,true), (3,false), (3,false), (3,true)]
theorem covered181 : Certified keys181 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys182 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (2,false), (2,true), (2,true), (2,true), (2,true), (2,true)]
theorem covered182 : Certified keys182 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys183 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (2,false), (2,false), (2,true), (2,true), (2,true), (2,true)]
theorem covered183 : Certified keys183 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys184 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (2,false), (2,false), (2,false), (2,true), (2,true), (2,true)]
theorem covered184 : Certified keys184 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys185 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,true), (3,true)]
theorem covered185 : Certified keys185 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys186 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,false), (3,true)]
theorem covered186 : Certified keys186 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys187 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,false), (3,false)]
theorem covered187 : Certified keys187 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys188 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,true), (2,true), (3,false), (3,false)]
theorem covered188 : Certified keys188 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys189 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,false), (1,true), (2,false), (2,true), (2,true), (2,true), (2,true)]
theorem covered189 : Certified keys189 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
