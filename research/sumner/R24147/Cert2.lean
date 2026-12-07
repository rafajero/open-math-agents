import Transport
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key32 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (3,true)]
theorem covered32 : Certified key32 := by
  refine ⟨(3,false),Or.inr ⟨true,0,1,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key33 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,true), (3,true), (3,true), (3,false)]
theorem covered33 : Certified key33 := by
  refine ⟨(3,true),Or.inr ⟨false,0,1,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key34 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,false), (3,false)]
theorem covered34 : Certified key34 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def key35 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,true), (3,true), (3,true), (3,true)]
theorem covered35 : Certified key35 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def key36 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,true)]
theorem covered36 : Certified key36 := by
  refine ⟨(0,true),Or.inl ?_⟩
  decide +kernel
def key37 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,true), (2,false), (3,true), (3,false)]
theorem covered37 : Certified key37 := by
  refine ⟨(0,false),Or.inl ?_⟩
  decide +kernel
def key38 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (2,true), (3,false), (3,false)]
theorem covered38 : Certified key38 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def key39 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,true), (2,false), (3,true), (3,true)]
theorem covered39 : Certified key39 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def key40 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,true), (2,true), (2,true)]
theorem covered40 : Certified key40 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key41 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (2,true), (2,false), (2,false), (2,false)]
theorem covered41 : Certified key41 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key42 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,true), (2,true)]
theorem covered42 : Certified key42 := by
  refine ⟨(2,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key43 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (2,true), (2,true), (2,false), (2,false)]
theorem covered43 : Certified key43 := by
  refine ⟨(2,true),Or.inr ⟨false,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key44 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false), (2,true)]
theorem covered44 : Certified key44 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key45 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (2,true), (2,true), (2,true), (2,false)]
theorem covered45 : Certified key45 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key46 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (2,false), (2,false), (2,false), (2,false)]
theorem covered46 : Certified key46 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key47 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (2,true), (2,true), (2,true), (2,true)]
theorem covered47 : Certified key47 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
end Sumner.SixAudit
