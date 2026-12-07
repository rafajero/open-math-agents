import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys260 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered260 : Certified keys260 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys261 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,true), (2,false), (2,true), (2,true)]
theorem covered261 : Certified keys261 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys262 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,true), (2,false), (2,false), (2,true)]
theorem covered262 : Certified keys262 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys263 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,true), (2,false), (2,false), (2,false)]
theorem covered263 : Certified keys263 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys264 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,true), (1,true), (1,true), (1,true)]
theorem covered264 : Certified keys264 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys265 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,false), (1,true), (1,true), (1,true)]
theorem covered265 : Certified keys265 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys266 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,false), (1,false), (1,true), (1,true)]
theorem covered266 : Certified keys266 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys267 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,false), (1,false), (1,false), (1,true)]
theorem covered267 : Certified keys267 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys268 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,false), (1,false), (1,false), (1,false)]
theorem covered268 : Certified keys268 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys269 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered269 : Certified keys269 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
