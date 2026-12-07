import Transport
open Finset Sumner.Repeated
namespace Sumner.SixAudit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def key16 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (3,true)]
theorem covered16 : Certified key16 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def key17 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (3,true), (3,true), (3,false)]
theorem covered17 : Certified key17 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def key18 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (3,false), (3,false), (3,false)]
theorem covered18 : Certified key18 := by
  refine ⟨(3,false),Or.inl ?_⟩
  decide +kernel
def key19 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (3,true), (3,true), (3,true)]
theorem covered19 : Certified key19 := by
  refine ⟨(3,true),Or.inl ?_⟩
  decide +kernel
def key20 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,true), (3,true)]
theorem covered20 : Certified key20 := by
  refine ⟨(2,true),Or.inr ⟨true,0,1,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key21 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (2,false), (3,false), (3,false)]
theorem covered21 : Certified key21 := by
  refine ⟨(2,false),Or.inr ⟨false,0,1,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key22 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,true)]
theorem covered22 : Certified key22 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key23 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (2,false), (3,true), (3,false)]
theorem covered23 : Certified key23 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key24 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (3,false), (3,false)]
theorem covered24 : Certified key24 := by
  refine ⟨(3,false),Or.inr ⟨true,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key25 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (2,false), (3,true), (3,true)]
theorem covered25 : Certified key25 := by
  refine ⟨(3,true),Or.inr ⟨false,0,1,2,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key26 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (3,false)]
theorem covered26 : Certified key26 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key27 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,false), (2,false), (2,false), (3,true)]
theorem covered27 : Certified key27 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key28 : Fin 6 → Fin 3 × Bool := ![(0,true), (1,true), (2,true), (2,true), (2,true), (2,true)]
theorem covered28 : Certified key28 := by
  refine ⟨(2,true),Or.inl ?_⟩
  decide +kernel
def key29 : Fin 6 → Fin 3 × Bool := ![(0,false), (1,false), (2,false), (2,false), (2,false), (2,false)]
theorem covered29 : Certified key29 := by
  refine ⟨(2,false),Or.inl ?_⟩
  decide +kernel
def key30 : Fin 6 → Fin 4 × Bool := ![(0,true), (1,true), (2,false), (3,false), (3,true), (3,true)]
theorem covered30 : Certified key30 := by
  refine ⟨(2,false),Or.inr ⟨true,0,1,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
def key31 : Fin 6 → Fin 4 × Bool := ![(0,false), (1,false), (2,true), (3,true), (3,false), (3,false)]
theorem covered31 : Certified key31 := by
  refine ⟨(2,true),Or.inr ⟨false,0,1,3,by decide,by decide,by decide,?_⟩⟩
  decide +kernel
end Sumner.SixAudit
