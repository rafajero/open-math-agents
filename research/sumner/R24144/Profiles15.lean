import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys150 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,true), (2,true), (2,true), (2,true)]
theorem covered150 : Certified keys150 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys151 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (3,false), (3,false), (3,true)]
theorem covered151 : Certified keys151 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys152 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (3,false), (3,false), (3,false)]
theorem covered152 : Certified keys152 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def keys153 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (2,true), (2,true), (2,true)]
theorem covered153 : Certified keys153 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys154 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (2,false), (2,true), (2,true)]
theorem covered154 : Certified keys154 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys155 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (2,false), (2,false), (2,true)]
theorem covered155 : Certified keys155 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys156 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (2,false), (2,false), (2,false), (2,false), (2,false)]
theorem covered156 : Certified keys156 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def keys157 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,true), (2,true), (2,true), (3,false)]
theorem covered157 : Certified keys157 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def keys158 : Fin 8 → Fin 3 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,true), (2,true), (2,true), (2,true)]
theorem covered158 : Certified keys158 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys159 : Fin 8 → Fin 4 × Bool := ![(0,true), (1,true), (1,true), (1,true), (2,false), (3,false), (3,true), (3,true)]
theorem covered159 : Certified keys159 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
