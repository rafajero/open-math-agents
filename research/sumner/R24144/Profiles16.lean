import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys160 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (3,false), (3,false), (3,true)]
theorem covered160 : Certified keys160 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys161 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (3,false), (3,false), (3,false)]
theorem covered161 : Certified keys161 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys162 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,true), (3,false), (3,true)]
theorem covered162 : Certified keys162 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys163 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,true), (3,false), (3,false)]
theorem covered163 : Certified keys163 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys164 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,true), (2,true), (2,true)]
theorem covered164 : Certified keys164 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys165 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,false), (3,false), (3,false)]
theorem covered165 : Certified keys165 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys166 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,false), (2,true), (2,true)]
theorem covered166 : Certified keys166 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys167 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,false), (2,false), (2,true)]
theorem covered167 : Certified keys167 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys168 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (2,false), (2,false), (2,false)]
theorem covered168 : Certified keys168 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys169 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (1,true), (2,false), (3,false), (3,true)]
theorem covered169 : Certified keys169 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
