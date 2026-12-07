import Transport
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key80 : Fin 6 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,false), (1,true)]
theorem covered80 : Certified key80 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key81 : Fin 6 → Fin 2 × Bool := ![(0,false), (1,true), (1,true), (1,true), (1,true), (1,false)]
theorem covered81 : Certified key81 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key82 : Fin 6 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,false), (1,false)]
theorem covered82 : Certified key82 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key83 : Fin 6 → Fin 2 × Bool := ![(0,false), (1,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered83 : Certified key83 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key84 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (1,true), (1,true), (1,true), (1,true)]
theorem covered84 : Certified key84 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key85 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (1,false), (1,false), (1,false), (1,false)]
theorem covered85 : Certified key85 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key86 : Fin 6 → Fin 3 × Bool := ![(0,true), (0,true), (1,false), (1,true), (2,false), (2,true)]
theorem covered86 : Certified key86 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key87 : Fin 6 → Fin 3 × Bool := ![(0,false), (0,false), (1,true), (1,false), (2,true), (2,false)]
theorem covered87 : Certified key87 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key88 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,true), (1,true)]
theorem covered88 : Certified key88 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key89 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (1,true), (1,true), (1,false), (1,false)]
theorem covered89 : Certified key89 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key90 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,false), (1,true)]
theorem covered90 : Certified key90 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key91 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (1,true), (1,true), (1,true), (1,false)]
theorem covered91 : Certified key91 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key92 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (1,false), (1,false), (1,false), (1,false)]
theorem covered92 : Certified key92 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def key93 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (1,true), (1,true), (1,true), (1,true)]
theorem covered93 : Certified key93 := by
  refine ⟨(1,true),Or.inl ?_⟩
  decide +kernel
def key94 : Fin 6 → Fin 2 × Bool := ![(0,true), (0,true), (0,true), (1,false), (1,true), (1,true)]
theorem covered94 : Certified key94 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key95 : Fin 6 → Fin 2 × Bool := ![(0,false), (0,false), (0,false), (1,true), (1,false), (1,false)]
theorem covered95 : Certified key95 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
end Sumner.SixAudit
