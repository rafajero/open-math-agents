import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys270 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,false), (1,true), (2,false), (2,true)]
theorem covered270 : Certified keys270 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys271 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,false), (1,true), (1,true), (1,true)]
theorem covered271 : Certified keys271 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys272 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,false), (1,false), (1,true), (1,true)]
theorem covered272 : Certified keys272 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys273 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,false), (1,false), (1,false), (1,true)]
theorem covered273 : Certified keys273 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys274 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (1,false), (1,false), (1,false), (1,false)]
theorem covered274 : Certified keys274 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys275 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (0,true), (1,false), (1,true), (1,true)]
theorem covered275 : Certified keys275 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys276 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (0,true), (1,false), (1,false), (1,true)]
theorem covered276 : Certified keys276 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys277 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (0,true), (0,true), (0,true), (1,false), (1,true)]
theorem covered277 : Certified keys277 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys278 : Fin 8 → Fin 1 × Bool := ![(0,true), (0,true), (0,true), (0,true), (0,true), (0,true), (0,true), (0,true)]
theorem covered278 : Certified keys278 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys279 : Fin 8 → Fin 4 × Bool := ![(0,false), (0,true), (1,false), (1,true), (2,false), (2,true), (3,false), (3,true)]
theorem covered279 : Certified keys279 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
