import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys280 : Fin 8 → Fin 3 × Bool := ![(0,false), (0,true), (1,false), (1,true), (2,false), (2,true), (2,true), (2,true)]
theorem covered280 : Certified keys280 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys281 : Fin 8 → Fin 3 × Bool := ![(0,false), (0,true), (1,false), (1,true), (2,false), (2,false), (2,true), (2,true)]
theorem covered281 : Certified keys281 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def keys282 : Fin 8 → Fin 3 × Bool := ![(0,false), (0,true), (1,false), (1,true), (1,true), (2,false), (2,true), (2,true)]
theorem covered282 : Certified keys282 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys283 : Fin 8 → Fin 3 × Bool := ![(0,false), (0,true), (1,false), (1,true), (1,true), (2,false), (2,false), (2,true)]
theorem covered283 : Certified keys283 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys284 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered284 : Certified keys284 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys285 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,false), (1,true), (1,true), (1,true), (1,true)]
theorem covered285 : Certified keys285 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys286 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (1,false), (1,false), (1,false), (1,true), (1,true), (1,true)]
theorem covered286 : Certified keys286 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def keys287 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (1,false), (1,true), (1,true), (1,true), (1,true)]
theorem covered287 : Certified keys287 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys288 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (1,false), (1,false), (1,true), (1,true), (1,true)]
theorem covered288 : Certified keys288 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys289 : Fin 8 → Fin 2 × Bool := ![(0,false), (0,true), (0,true), (1,false), (1,false), (1,false), (1,true), (1,true)]
theorem covered289 : Certified keys289 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
