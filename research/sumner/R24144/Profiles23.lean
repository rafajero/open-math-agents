import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys230 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,false), (2,true), (2,true)]
theorem covered230 : Certified keys230 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys231 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,false), (2,false), (2,true)]
theorem covered231 : Certified keys231 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys232 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,false), (2,false), (2,false)]
theorem covered232 : Certified keys232 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys233 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (2,true), (2,true), (2,true)]
theorem covered233 : Certified keys233 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys234 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (2,false), (2,true), (2,true)]
theorem covered234 : Certified keys234 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys235 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (2,false), (2,false), (2,true)]
theorem covered235 : Certified keys235 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys236 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (2,false), (2,false), (2,false)]
theorem covered236 : Certified keys236 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys237 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (1,true), (2,false), (2,true)]
theorem covered237 : Certified keys237 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys238 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (1,true), (2,false), (2,false)]
theorem covered238 : Certified keys238 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys239 : Fin 8 → Fin 2 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered239 : Certified keys239 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
