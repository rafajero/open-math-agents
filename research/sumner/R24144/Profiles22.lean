import Transport
open Finset Sumner.Repeated
namespace Sumner.ProfileAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keys220 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,false), (1,false), (1,true), (1,true)]
theorem covered220 : Certified keys220 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys221 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,false), (1,false), (1,false), (1,true)]
theorem covered221 : Certified keys221 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys222 : Fin 8 → Fin 2 × Bool := ![(0,true), (1,false), (1,false), (1,false), (1,false), (1,false), (1,false), (1,false)]
theorem covered222 : Certified keys222 := by
  refine ⟨(1,false),Or.inl ?_⟩
  decide +kernel
def keys223 : Fin 8 → Fin 4 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,true), (2,true), (3,true), (3,true)]
theorem covered223 : Certified keys223 := by
  refine ⟨(0,true),Or.inr ⟨true,1,2,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys224 : Fin 8 → Fin 4 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,true), (2,true), (3,false), (3,true)]
theorem covered224 : Certified keys224 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys225 : Fin 8 → Fin 4 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,true), (2,true), (3,false), (3,false)]
theorem covered225 : Certified keys225 := by
  refine ⟨(3,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def keys226 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,true), (2,true), (2,true), (2,true)]
theorem covered226 : Certified keys226 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def keys227 : Fin 8 → Fin 4 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,true), (3,false), (3,true)]
theorem covered227 : Certified keys227 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys228 : Fin 8 → Fin 4 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,true), (3,false), (3,false)]
theorem covered228 : Certified keys228 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def keys229 : Fin 8 → Fin 3 × Bool := ![(0,true), (0,true), (1,true), (1,true), (2,false), (2,true), (2,true), (2,true)]
theorem covered229 : Certified keys229 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
end Sumner.ProfileAudit
