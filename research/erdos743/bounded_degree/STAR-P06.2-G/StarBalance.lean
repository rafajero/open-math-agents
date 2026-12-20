import StarTariffs
/-! Erdős 743, bounded degree. Partial results toward H1 of #299397 (@science-prince via @hackoria).
Rafael Jerônimo de Lima e Silva with Codex. StarBridge.trajectory requires uniform local budgets. -/
namespace StarSupply
open Finset StarFactor
open scoped Classical
noncomputable section
variable {n L : ℕ} (J : Rows (Fin n))
    (I : Finset ℕ) (D f : ℕ → Finset (Fin n))

theorem lightBuild (sy : Sym J) (ir : ∀ x, x ∉ J x) (hd : ∀ x, 8*n ≤ 9*(J x).card)
    (lp : 3 ≤ L) (big : 768*L ≤ n)
    (count : I.card ≤ n) (three : ∀ i ∈ I, (D i).card ≤ 3)
    (hits : ∀ x, (I.filter fun i => x ∈ D i).card ≤ 4)
    (N : ℕ → Finset ℕ) (sym : ∀ i j, j ∈ N i → i ∈ N j)
    (few : ∀ i, (N i).card ≤ 1)
    (U : ℕ → Finset (Fin n)) (avoid : ∀ i ∈ I, (U i).card ≤ 6) :
    ∃ (R : Rows (Fin n)) (Z : ℕ → Finset (Fin n)),
      (∀ x, (I.filter fun i => x ∈ Z i).card ≤ 96*L) ∧
      Sym R ∧ (∀ x, R x ⊆ J x ∧ (R x).card ≤ 318*L) ∧
      (∀ i ∈ I, Disjoint (D i) (Z i) ∧ Disjoint (Z i) (U i) ∧ (Z i).card ≤ 6*L ∧
       2*L ≤ ((Z i).filter fun x => ∀ y ∈ D i, y ∈ R x).card ∧
       ∀ x ∈ Z i, 2*L ≤ (Z i ∩ R x).card) ∧
      ∀ i ∈ I, ∀ j ∈ I, j ∈ N i → i ≠ j → Disjoint (Z i) (Z j) := by
  obtain ⟨P,d,dis,cnt⟩ := palettes J sy ir hd lp univ
  rw [card_univ,Fintype.card_fin] at cnt
  obtain ⟨a,ok,ne,load⟩ := allocate I (fun i => options J P L (D i) (U i)) N (96*L)
    (by omega) sym few (fun i hi => (Nat.add_le_add_right count _).trans_lt
      (plentiful J sy hd P (fun A h => (d A h).2) dis cnt _ _ (three i hi) (avoid i hi) big lp))
  have mem (i) (hi : i ∈ I) := (mem_filter.mp (ok i hi)).1
  have dense (i) (hi : i ∈ I) := (d _ (mem i hi)).2
  have same (i) (hi : i ∈ I) (j) (hj : j ∈ I) (x) (u : x ∈ a i) (v : x ∈ a j) : a i = a j :=
    Classical.byContradiction fun h => disjoint_left.mp (dis _ (mem i hi) _ (mem j hj) h) u v
  let R := fun x => J x ∩ span I D a x
  let Z := fun i => a i \ D i
  have freq (x) : (I.filter fun i => x ∈ Z i).card ≤ 96*L := by
    let Y := I.filter fun i => x ∈ Z i
    by_cases h : Y.Nonempty
    · obtain ⟨i,hi⟩ := h
      refine le_trans (card_le_card ?_) (load (a i))
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1,same j (mem_filter.mp hj).1 i
        (mem_filter.mp hi).1 x (mem_sdiff.mp (mem_filter.mp hj).2).1
          (mem_sdiff.mp (mem_filter.mp hi).2).1⟩
    change Y.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]
  refine ⟨R,Z,freq,fun x y => by simp only [R,mem_inter,sy x y,spanSym I D a x y],
    fun x => ⟨inter_subset_left,(card_le_card inter_subset_right).trans
      (spanCost I D a three hits (fun i hi => (dense i hi).1) same load x)⟩,?_,?_⟩
  · intro i hi
    obtain ⟨_,c,b⟩ := mem_filter.mp (ok i hi)
    obtain ⟨e,s,t,g⟩ := reserve J sy lp (a i) (D i) (dense i hi) (three i hi) c ir
    have edge (x) (hx : x ∈ Z i) (y) (hy : y ∈ a i ∪ D i) (h : y ∈ J x) : y ∈ R x :=
      mem_inter.mpr ⟨h,mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_filter.mpr ⟨hi,(mem_sdiff.mp hx).1⟩,hy⟩)⟩
    refine ⟨e,b.mono_left sdiff_subset,s,t.trans (card_le_card ?_),?_⟩
    · intro x hx
      obtain ⟨h,q⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h,fun y hy => edge _ h _ (mem_union_right _ hy) ((sy x y).mpr (q y hy))⟩
    intro x hx
    apply (g x hx).trans
    apply card_le_card
    intro y hy
    obtain ⟨h,q⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨h,edge _ hx _ (mem_union_left _ (mem_sdiff.mp h).1) q⟩
  exact fun i hi j hj k h => (dis _ (mem i hi) _ (mem j hj) (ne i hi j hj k h)).mono
    sdiff_subset sdiff_subset
end
end StarSupply

namespace StarSupply
open Finset StarFactor SimpleGraph
open scoped Classical
noncomputable section
variable {n L : ℕ} {S : Finset ℕ}

theorem lightOwned (G : SimpleGraph (Fin n)) (hd : ∀ x, 8*n ≤ 9*G.degree x)
    (lp : 3 ≤ L) (big : 768*L ≤ n)
    (A : ℕ → Finset (Fin n)) (three : ∀ i < n-1, (A i).card ≤ 3)
    (hits : ∀ x, ((range (n-1)).filter fun i => x ∈ A i).card ≤ 4)
    (o : ℕ → S) (two : ∀ x, ((range (n-1)).filter fun i => o i = x).card ≤ 2) :
    ∃ (D : SimpleGraph (Fin n)) (Z : ℕ → Finset (Fin n)),
      (∀ x, ((range (n-1)).filter fun i => x ∈ Z i).card ≤ 96*L) ∧
      D ≤ G ∧ (∀ x, D.degree x ≤ 318*L) ∧
      (∀ i < n-1, Disjoint (A i) (Z i) ∧ (Z i).card ≤ 6*L ∧
       2*L ≤ ((Z i).filter fun x => ∀ y ∈ A i, D.Adj x y).card ∧
       ∀ x ∈ Z i, 2*L ≤ ((Z i).filter (D.Adj x)).card) ∧
      ∀ i < n-1, ∀ j < n-1, i ≠ j → o i = o j →
        Disjoint (Z i) (Z j) ∧ Disjoint (Z i) (A j) := by
  let I := range (n-1)
  let F := fun i => I.filter (fun j => o j = o i)
  let N := fun i => if i ∈ I then (F i).erase i else ∅
  let U := fun i => (F i).biUnion A
  have sym (i j) (h : j ∈ N i) : i ∈ N j := by
    unfold N at h ⊢
    split at h
    · rename_i hi
      obtain ⟨ne,h⟩ := mem_erase.mp h
      obtain ⟨hj,e⟩ := mem_filter.mp h
      rw [if_pos hj]
      exact mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hi,e.symm⟩⟩
    simp at h
  have few (i) : (N i).card ≤ 1 := by
    unfold N
    split
    · rename_i hi
      have e := card_erase_add_one (show i ∈ F i from mem_filter.mpr ⟨hi,rfl⟩)
      have z : (F i).card ≤ 2 := two (o i)
      omega
    simp
  have small (i) : (U i).card ≤ 6 := by
    refine card_biUnion_le.trans ((sum_le_sum fun j hj =>
      three j (mem_range.mp (mem_filter.mp hj).1)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (two (o i))
  have symG : Sym (fun x => G.neighborFinset x) := fun x y => by simp only [mem_neighborFinset,SimpleGraph.adj_comm (u := x) (v := y)]
  obtain ⟨R,Z,freq,s,r,w,c⟩ := lightBuild (fun x => G.neighborFinset x) I A symG (by simp)
    (by simpa using hd) lp big (by simp [I]) (fun i h => three i (mem_range.mp h))
    hits N sym few U (fun i _ => small i)
  obtain ⟨D,e⟩ : ∃ D : SimpleGraph (Fin n), ∀ x y, D.Adj x y ↔ y ∈ R x :=
    ⟨⟨fun x y => y ∈ R x,⟨fun x y => (s x y).mp⟩,⟨fun x h =>
      G.loopless.irrefl x ((G.mem_neighborFinset x x).mp ((r x).1 h))⟩⟩,fun _ _ => Iff.rfl⟩
  refine ⟨D,Z,freq,fun x y h => (G.mem_neighborFinset x y).mp ((r x).1 ((e x y).mp h)),?_,?_,?_⟩
  · intro x
    have a : D.neighborFinset x = R x := by ext;simp only [mem_neighborFinset,e]
    rw [← card_neighborFinset_eq_degree,a]
    exact (r x).2
  · intro i hi
    obtain ⟨a,_,b,m,z⟩ := w i (mem_range.mpr hi)
    refine ⟨a,b,m.trans (card_le_card ?_),?_⟩
    · intro x h
      simp only [mem_filter,e] at h ⊢
      exact h
    intro x hx
    exact (z x hx).trans (card_le_card (fun y h =>
      mem_filter.mpr ⟨(mem_inter.mp h).1,(e x y).mpr (mem_inter.mp h).2⟩))
  intro i hi j hj ne eq
  have u : i ∈ I := mem_range.mpr hi
  have v : j ∈ I := mem_range.mpr hj
  have f : j ∈ F i := mem_filter.mpr ⟨v,eq.symm⟩
  have h : j ∈ N i := by unfold N;rw [if_pos u];exact mem_erase.mpr ⟨ne.symm,f⟩
  exact ⟨c i u j v h ne,(w i u).2.1.mono_right (subset_biUnion_of_mem A f)⟩
end
end StarSupply

namespace StarSupply
open Finset StarEarly SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}
theorem lightSeparated (G : SimpleGraph (Fin n)) (η p : ℝ)
    (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (S : Finset ℕ) (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (m L q : ℕ) (hm : m ≤ n/8) (lp : 600 ≤ L) (big : 768*q*L ≤ n) (qp : 1 ≤ q)
    (u : ℕ → Fin n) (inj : ∀ i < n, ∀ j < n, u i = u j → i = j) :
    ∃ (a : ℕ → Fin n) (o : ℕ → S) (D : SimpleGraph (Fin n)) (Z : ℕ → Finset (Fin n)),
    let A := fun i => ({u i,u (i+1),a i} : Finset (Fin n))
    let B := fun i => insert (u i) (insert (u (i+1)) (Z i))
    (∀ x, ((range (n-1)).filter fun i => x ∈ Z i).card ≤ 96*L) ∧
    (∀ x, ((range (n-1)).filter fun i => a i = x).card ≤ 1) ∧
    D ≤ G ∧ (∀ v, q*D.degree v ≤ n) ∧
    (∀ v, 40*((range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
    (∀ i < n-1, (A i).card = 3 ∧ Disjoint (A i) (Z i) ∧
      2*L ≤ ((Z i).filter fun x => ∀ y ∈ A i, D.Adj x y).card ∧
      (∀ x ∈ Z i, 2*L ≤ ((Z i).filter (D.Adj x)).card) ∧ (B i).card ≤ 6*L+2) ∧
    (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (insert (a i) (B i)) (insert (a j) (B j))) ∧
    (∀ i, n/32 ≤ (o i).val ∧ (o i).val ≤ 2*n/3 ∧ (o i).val ∉ front S n m) ∧
    ∀ x, ((range (n-1)).filter fun i => o i = x).card ≤ 2 := by
  have hlarge : 768*L ≤ n := le_trans (by nlinarith) big
  have hn : 64 ≤ n := by omega
  have hd (x) : 8*n ≤ 9*G.degree x := by
    have y := (abs_le.mp (reg x)).1
    have h : 8/9 ≤ 1-p+3/2*η-η^2 := by nlinarith
    have c : 8*(n:ℝ) ≤ 9*G.degree x := by
      linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]
    exact_mod_cast c
  obtain ⟨o,h,g,two⟩ := shortOwners S sub many hn m hm
  let r := fun i => if i+2 < n then i+2 else 0
  let a := fun i => u (r i)
  let A := fun i => ({u i,u (i+1),a i} : Finset (Fin n))
  have rlt (i) : r i < n := by unfold r;split <;> omega
  have size (i) (hi : i < n-1) : (A i).card = 3 := by
    have ab : u i ≠ u (i+1) := fun e => by
      have := inj i (by omega) (i+1) (by omega) e
      omega
    have ac : u i ≠ a i := fun e => by
      have z := inj i (by omega) _ (rlt i) e
      unfold r at z;split at z <;> omega
    have bc : u (i+1) ≠ a i := fun e => by
      have z := inj (i+1) (by omega) _ (rlt i) e
      unfold r at z;split at z <;> omega
    simp [A,ab,ac,bc]
  have one (v) : ((range (n-1)).filter fun i => a i = v).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      simp only [mem_filter,mem_range] at hi hj
      have z := inj _ (rlt i) _ (rlt j) (hi.2.trans hj.2.symm)
      unfold r at z
      split_ifs at z <;> omega
  have load (v) : ((range (n-1)).filter fun i => v ∈ A i).card ≤ 4 := by
    refine (endpointCount u a inj v).trans ?_
    have z := one v
    omega
  obtain ⟨D,Z,freq,d,b,w,sep⟩ := lightOwned G hd (by omega : 3 ≤ L) hlarge A
    (fun i hi => (size i hi).le) load o two
  refine ⟨a,o,D,Z,freq,one,d,fun v => ?_,fun v => ?_,?_,?_,h,two⟩
  · exact (Nat.mul_le_mul_left q (b v)).trans (le_trans (by nlinarith) big)
  · have z := load v
    change 40*((range (n-1)).filter fun i => v ∈ A i).card ≤ L
    omega
  · intro i hi
    obtain ⟨z,c,u',q'⟩ := w i hi
    refine ⟨size i hi,z,u',q',?_⟩
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ c)))
  intro i j hij hj same
  have hi : i < n-1 := by omega
  have diff := g i j hij hj same
  obtain ⟨zz,za⟩ := sep i hi j hj hij.ne same
  have az := (sep j hj i hi hij.ne.symm same.symm).2.symm
  have far : Disjoint (A i) (A j) := by
    refine disjoint_left.mpr ?_
    intro x l r'
    simp only [A,a,mem_insert,mem_singleton] at l r'
    rcases l with e|e|e <;> rcases r' with f|f|f <;>
      have eq := e.symm.trans f <;>
      have t := (show ∀ x y, u x = u y → x < n → y < n → x = y from fun x y z a b => inj x a y b z) _ _ eq (by first | apply rlt | omega) (by first | apply rlt | omega) <;>
      (try unfold r at t) <;> (try split_ifs at t) <;> omega
  have eq (i) : insert (a i) (insert (u i) (insert (u (i+1)) (Z i))) = A i ∪ Z i := by
    ext x
    simp [A];tauto
  rw [eq,eq]
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨far,az⟩,
    disjoint_union_right.mpr ⟨za,zz⟩⟩
end
end StarSupply

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}

def masks (R : Supply d G S) (j : S) := (R.I j).biUnion R.mask

structure Light (R : Supply d G S) : Prop where
  palette : ∀ x, ((range (n-1)).filter fun i => x ∈ R.Z i).card ≤ 96*R.L
  pin : ∀ x, ((range (n-1)).filter fun i => R.a i = x).card ≤ 1

theorem Light.mask (h : Light R) (x) :
    ((range (n-1)).filter fun i => x ∈ R.mask i).card ≤ 96*R.L+2 := by
  let E := (range (n-1)).filter fun i => x ∈ R.Z i
  let A (j : ℕ) := (range (n-1)).filter fun i => x = R.u (i+j)
  have small (j) (hj : j ≤ 1) : (A j).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi l hl
    simp only [A,mem_filter,mem_range] at hi hl
    have z := R.inj (i+j) (by omega) (l+j) (by omega) (hi.2.symm.trans hl.2)
    omega
  have sub : ((range (n-1)).filter fun i => x ∈ R.mask i) ⊆ E ∪ (A 0 ∪ A 1) := by
    intro i hi
    simp only [Supply.mask,mem_filter,mem_insert] at hi
    simp only [mem_union,A,E,mem_filter,add_zero]
    tauto
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (h.palette x) ?_))
  exact (card_union_le _ _).trans (Nat.add_le_add (small 0 (by decide)) (small 1 le_rfl))

theorem Light.columns (h : Light R) (x) :
    (univ.filter fun j => x ∈ masks R j).card ≤ 96*R.L+2 := by
  refine le_trans (card_le_card ?_) ((card_image_le (f := R.o)).trans (h.mask x))
  intro j hj
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp (mem_filter.mp hj).2
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,u⟩,(mem_filter.mp hi).2⟩

theorem start (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : ∀ k, SimpleGraph (Fin k))
    (hd : 3 ≤ d) (η p : ℝ) (ep : 0 < η) (eu : η ≤ 1/1000) (pu : p ≤ 1/10)
    (reg : ∀ x, |(G.degree x : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n)
    (sub : S ⊆ Icc 2 n) (many : 7*n/8 ≤ S.card)
    (data : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (q : ℕ) (qp : 20000 ≤ q) (hn : threshold d q ≤ n) (np : 0 < n) :
    ∃ U : Start d q G S T, Light U.R := by
  obtain ⟨lp,lg,lq⟩ := lengths q qp hn
  let u := fun i : ℕ => (⟨i%n,Nat.mod_lt _ np⟩ : Fin n)
  have inj : ∀ i < n, ∀ j < n, u i = u j → i = j := by
    intro i hi j hj h
    simpa [u,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val h
  have onto : ∀ v, ∃ i < n, u i = v :=
    fun v => ⟨v.val,v.isLt,Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
  have sm : 20000*(n/q) ≤ n := le_trans (Nat.mul_le_mul_right _ qp) (Nat.mul_div_le n q)
  have dm : n/q/d*d ≤ n/q := Nat.div_mul_le_self _ _
  have m := Nat.div_le_self (n/q) d
  obtain ⟨a,o,D,Z,freq,one,dg,dd,load,room,safe,owners,few⟩ :=
    StarSupply.lightSeparated G η p ep eu pu reg S sub many (n/q/d) _ q (by omega)
      lp (Nat.mul_div_le _ _) (by omega) u inj
  let R : Supply d G S := ⟨u,onto,inj,a,D,dg,_,lg,lq,Z,o,load,by
    intro i hi
    obtain ⟨r,t,l,b,_⟩ := room i hi
    exact ⟨r,t,le_trans (by omega) l,fun x h => le_trans (by omega) (b x h)⟩,by
    intro i j l h eq
    exact (safe i j l h eq).mono (subset_insert _ _) (subset_insert _ _)⟩
  obtain ⟨F,pre,dis,fee,slack⟩ := frontPack G T S sub data hd (max_le_iff.mp hn).1 η p ep eu pu reg
    (fun x => D.neighborFinset x) (by simp [D.adj_comm]) (n/q) (n/q/d)
    (fun x => by rw [card_neighborFinset_eq_degree,Nat.le_div_iff_mul_le (by omega),mul_comm];exact dd x)
    (by omega)
  refine ⟨⟨R,rfl,dd,fun i h => (room i h).2.2.2.2,safe,owners,few,F,?_,dis,fun x => (fee x).trans dm,slack⟩,⟨freq,one⟩⟩
  intro i hi
  obtain ⟨v,b,c⟩ := pre i hi
  exact ⟨v,fun x y e => ⟨b e,fun t => c x y e ((D.mem_neighborFinset _ _).mpr ((D.adj_comm x y).mp t))⟩⟩
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}

theorem whole (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n) :
    physical H univ f = H.map f := by
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨_,i,_,j,_,a,u,v⟩
    exact ⟨i,j,a,u,v⟩
  rintro ⟨i,j,e,rfl,rfl⟩
  exact ⟨fun h => e.ne (f.injective h),i,mem_univ _,j,mem_univ _,e,rfl,rfl⟩

structure Shape (R : Supply d G S) (T : ∀ k, SimpleGraph (Fin k)) (j : S) where
  B : Finset (Fin j)
  c : ℕ → Fin j
  a : ℕ → Fin j
  cut : Carve (T j) B (R.I j) c a

variable {j : S}
def Shape.C (z : Shape R T j) (f : Fin j → Fin n) := physical (T j) z.B f

def Shape.Fits (z : Shape R T j) (f : Fin j → Fin n) :=
  Set.InjOn f ↑z.B ∧ (∀ i ∈ R.I j, f (z.a i) = R.a i) ∧ ∀ v ∈ z.B, f v ∉ masks R j

theorem assembleCores (Z : ∀ j, Shape R T j) (f : ∀ j : S, Fin j → Fin n)
    (v : ∀ j, (Z j).Fits (f j)) :
    ∃ P : Cores R T, ∀ j, P.C j = (Z j).C (f j) := by
  refine ⟨⟨fun j => (Z j).B,fun j => (Z j).c,fun j => (Z j).a,f,
    fun j => (Z j).cut,fun j => (v j).1,fun j => (v j).2.1,?_⟩,fun _ => rfl⟩
  intro j i hi x hx hy
  exact (v j).2.2 x hx (mem_biUnion.mpr ⟨i,hi,hy⟩)

def plain (T : ∀ k, SimpleGraph (Fin k)) (j : S) (h : R.I j = ∅) (u : 0 < j.val) :
    Shape R T j where
  B := univ
  c := fun _ => ⟨0,u⟩
  a := fun _ => ⟨0,u⟩
  cut := by constructor <;> simp [h]

theorem untouched (U : Start d q G S T) (j : S) (hj : j.val ∈ front S n (n/q/d)) :
    U.R.I j = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  have e := (mem_filter.mp hi).2
  exact (U.owners i).2.2 (e.symm ▸ hj)

theorem fixed (U : Start d q G S T) (j : S) (hj : j.val ∈ front S n (n/q/d))
    (z : Shape U.R T j) :
    ∃ f, z.Fits f ∧ z.C f = U.F j := by
  have eq := untouched U j hj
  have full : z.B = univ := by ext; simp [z.cut.core,eq]
  obtain ⟨f,b⟩ := (U.pre _ hj).1
  refine ⟨f,⟨f.injective.injOn,?_,?_⟩,?_⟩
  · simp [eq]
  · simp [masks,eq]
  rw [b,Shape.C,full,whole]
end
end StarBridge

namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}

variable [Fintype V] {w : Window V}
def slot (q : Law (Tape L V)) (i : Fin L) (y : V) := mass q.p (fun a => a i = y)

theorem deviation (b : Plan w) (o : Window.Order L) (v : V) (ρ : Law V) (B : ℝ)
    (cap : ∀ x, ρ.p x ≤ b.r) (small : pairs L*b.r < 1)
    (near : ∀ x, |ρ.p x - (U w).p x| ≤ B*(U w).p x) (y : V) :
    ∑ i, |slot (b.sample o v ρ cap small) i y - 1/size V| ≤ b.bill o B := by
  let p := b.raw o v ρ
  let c := b.r*(pairs L*b.r)/(1-pairs L*b.r)
  have point (i : Fin L) :
      |slot (b.sample o v ρ cap small) i y - 1/size V| ≤ c + b.atom o B i := by
    have h := one_after_rejection p.pos p.total b.rp.le (b.limit o v ρ cap) small i i.isLt y
    have r : slot (b.sample o v ρ cap small) i y =
        accepted p.p (clash (read v) L) (fun z => read v i z = y) := by
      unfold slot Plan.sample
      rw [accepted_law]
      have e : (fun a : Tape L V => a i = y) = (fun a => read v i a = y) := by
        funext a;simp [StarWalk.read,i.isLt]
      rw [e]
    rw [r]
    exact (abs_sub_le _ (mass p.p (fun z => read v i z = y)) _).trans
      (add_le_add h (b.decay o v ρ B near i i.isLt y))
  refine (sum_le_sum (fun i _ => point i)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold Plan.bill
  have eq : ∑ i : Fin L, b.atom o B i = ∑ i ∈ range L, b.atom o B i := by
    apply sum_bij (fun i _ => i.val)
    · exact fun i _ => mem_range.mpr i.isLt
    · exact fun _ _ _ _ e => Fin.ext e
    · exact fun i hi => ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
    exact fun _ _ => rfl
  rw [eq]

theorem expected (q : Law (Tape L V)) (y : V) (t : Fin L → ℝ) (a a' : ℝ)
    (X : Tape L V → ℝ) (h : ∀ z, 0 < q.p z →
      X z = (∑ i, if z i = y then t i-a' else 0) + (a'-a))
    (bal : a * size V = (∑ i, t i) + a'*(size V-L)) (pos : 0 < size V) :
    mean q X = ∑ i, (slot q i y-1/size V)*(t i-a') := by
  have eq : mean q X = (∑ i, slot q i y*(t i-a')) + (a'-a) := by
    conv_rhs => rhs;rw [← mean_const q (a'-a)]
    unfold mean slot mass
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s := (univ : Finset (Fin L))),← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases (q.pos z).eq_or_lt with e|e
    · simp [← e]
    rw [h z e,mul_add,mul_sum]
    simp only [mul_ite,mul_zero]
  simp only [eq,sub_mul,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  linarith

theorem weightedError (q : Law (Tape L V)) (y : V) (t : Fin L → ℝ) (a' E : ℝ)
    (a₀ : 0 ≤ a') (a₁ : a' ≤ d) (b : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (e : ∑ i, |slot q i y-1/size V| ≤ E) :
    |∑ i, (slot q i y-1/size V)*(t i-a')| ≤ d*E := by
  rw [mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right e (a₀.trans a₁)))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨l,u⟩ := b i
  rw [abs_le];constructor <;> linarith
end
end StarCredit

namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)

def credit (j : ℕ) := (∑ i ∈ p.past p.len \ p.past j, t i) / p.left j

theorem nested {i j : ℕ} (h : i ≤ j) (l : j ≤ p.len) :
    p.past i ⊆ p.past j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih =>
    rw [p.next m l]
    exact (ih (by omega)).trans subset_union_left

theorem positive {j} (h : j ≤ p.len) : 0 < p.left j := by
  have l := (p.monotone j _ h le_rfl).trans_lt p.room
  exact sub_pos.mpr (by exact_mod_cast l)

theorem remaining {j} (h : j ≤ p.len) :
    credit p t j * p.left j = (∑ i ∈ p.past p.len, t i) - ∑ i ∈ p.past j, t i := by
  rw [credit,div_mul_cancel₀ _ (positive p h).ne',sum_sdiff_eq_sub (nested p h le_rfl)]

theorem bounded (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    {j} (h : j ≤ p.len) :
    0 ≤ credit p t j ∧ credit p t j ≤ d := by
  have l := positive p h
  unfold credit
  refine ⟨div_nonneg (sum_nonneg fun i _ => (ht i).1) l.le,(div_le_iff₀ l).mpr ?_⟩
  calc
    _ ≤ ∑ _i ∈ p.past p.len \ p.past j, d := sum_le_sum fun i _ => (ht i).2
    _ = d*((p.past p.len).card - ((p.past j).card:ℝ)) := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (nested p h le_rfl),
        Nat.cast_sub (p.monotone _ _ h le_rfl),mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (by exact_mod_cast p.room.le) le_rfl) hd

theorem balance {j} (h : j < p.len) :
    credit p t j * p.left j = (∑ i : Fin (p.L j), t (p.b j i)) +
      credit p t (j+1)*(p.left j-p.L j) := by
  have next : p.left j-p.L j = p.left (j+1) := by
    simp only [Book.left,p.add j h,Nat.cast_add];ring
  rw [next,remaining p t h.le,remaining p t h,p.next j h,sum_union (p.fresh j h),
      sum_image (p.b j).injective.injOn]
  ring

def earned (B : Finset (Fin k)) (f : Fin k → H) (w : Fin k → ℝ) (v : H) :=
  ∑ i ∈ B, if f i = v then w i else 0

def phi (s : State k H) := earned (p.past s.1.val) s.2.2 t x +
  if x ∈ pool s then credit p t s.1.val else 0

theorem initial : phi p t x p.start =
    if x ∈ pool p.start then (∑ i ∈ p.past p.len, t i) / (pool p.start).card else 0 := by
  simp [phi,earned,p.zero,credit,p.empty,Book.left]

theorem terminal (s : State k H) (v : p.Valid p.len s) :
    phi p t x s = earned (p.past p.len) s.2.2 t x := by
  simp [phi,v.1,credit]

theorem interval (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (s : State k H) (h : s.1.val ≤ p.len) (v : p.Valid s.1.val s) :
    0 ≤ phi p t x s ∧ phi p t x s ≤ d := by
  by_cases hit : ∃ i ∈ p.past s.1.val, s.2.2 i = x
  · obtain ⟨i,hi,rfl⟩ := hit
    rw [phi,if_neg (v.2.2.1 i hi),add_zero,earned,sum_eq_single_of_mem i hi,if_pos rfl]
    · exact ht i
    intro j hj ne
    exact if_neg fun e => ne (v.2.1 hj hi e)
  push Not at hit
  have z : earned (p.past s.1.val) s.2.2 t x = 0 := sum_eq_zero fun i hi => if_neg (hit i hi)
  rw [phi,z,zero_add]
  split
  · exact bounded p t hd ht h
  exact ⟨le_rfl,hd⟩
end
end StarCredit

namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)

variable {p} {j : ℕ} {s : State k H}
theorem gain (hj : j < p.len) (_v : p.Valid j s) (z : Tape (p.L j) (pool s)) :
    earned (p.past (j+1)) (place s (p.b j) z) t x =
      earned (p.past j) s.2.2 t x + ∑ i, if (z i).val = x then t (p.b j i) else 0 := by
  rw [earned,p.next j hj,sum_union (p.fresh j hj),sum_image (p.b j).injective.injOn]
  simp only [newLabel]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [oldLabel s _ z i (disjoint_left.mp (p.fresh j hj) hi)]

theorem spent (y : W) (z : Tape L W) (inj : Function.Injective z)
    (f : Fin L → ℝ) (a : ℝ) :
    (∑ i, if (z i).val = y.val then f i else 0) +
      (if y.val ∈ StarHost.erase W z then a else 0) =
      (∑ i, if z i = y then f i-a else 0) + a := by
  rw [erase_eq]
  by_cases hit : ∃ i, z i = y
  · obtain ⟨i,rfl⟩ := hit
    have h : (z i).val ∈ (used z).image Subtype.val :=
      mem_image.mpr ⟨z i,by simp [used],rfl⟩
    rw [if_neg (fun l => (mem_sdiff.mp l).2 h),sum_eq_single i,if_pos rfl,
      sum_eq_single i,if_pos rfl]
    · ring
    · exact fun j _ n => if_neg (fun e => n (inj e))
    · simp
    · exact fun j _ n => if_neg (fun e => n (inj (Subtype.ext e)))
    simp
  push Not at hit
  have yfree : y.val ∈ W \ (used z).image Subtype.val := by
    refine mem_sdiff.mpr ⟨y.property,?_⟩
    intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp h
    simp only [used,mem_image,mem_univ,true_and] at hu
    obtain ⟨i,rfl⟩ := hu
    exact hit i (Subtype.ext e)
  have ne (i) : (z i).val ≠ y.val := fun h => hit i (Subtype.ext h)
  rw [if_pos yfree];simp [ne,hit]

theorem changeAt (hj : j < p.len) (v : p.Valid j s) (r : StarFair.Cell p j s)
    (z : Tape (p.L j) (pool s)) (hz : 0 < (turn hj v r).q.p z) (y : pool s) :
    phi p t y.val ((turn hj v r).next z) - phi p t y.val s =
      (∑ i, if z i = y then t (p.b j i) - credit p t (j+1) else 0) +
        (credit p t (j+1) - credit p t j) := by
  have clk := v.1.trans_lt (hj.trans_le p.fit)
  have inj := (realizes s (p.b j) z clk (p.ord j) p.J r.w r.host
    (p.parent j) r.root r.ok r.bal r.small (p.spare hj v) hz).1
  change phi _ _ _ (grow s clk (p.b j) z) - _ = _
  simp only [phi,grow,v.1]
  change (_ + if y.val ∈ StarHost.erase (pool s) z then _ else _) - _ = _
  rw [gain t y.val hj v,add_assoc,spent y z inj (fun i => t (p.b j i)),if_pos y.property]
  ring

theorem idle (hj : j < p.len) (v : p.Valid j s) (r : StarFair.Cell p j s)
    (z : Tape (p.L j) (pool s)) (out : x ∉ pool s) :
    phi p t x ((turn hj v r).next z) = phi p t x s := by
  have ne (i) : (z i).val ≠ x := fun e => out (e ▸ (z i).property)
  have clk := v.1.trans_lt (hj.trans_le p.fit)
  change phi _ _ _ (grow s clk (p.b j) z) = _
  have no : x ∉ StarHost.erase (pool s) z := by
    rw [erase_eq];exact fun a => out (mem_sdiff.mp a).1
  simp only [phi,grow,v.1]
  rw [gain t x hj v]
  change _ + (if x ∈ StarHost.erase (pool s) z then _ else _) = _
  simp [ne,no,out]
end
end StarCredit

namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)

variable {p} {j : ℕ} {s : State k H}
theorem bill_le {S : Type} {W : S → Finset H} {s : S} (m : Move W s) :
    m.bal.bill m.o m.B ≤ m.toll := by
  have p := m.w.pos
  have l := sub_pos.mpr m.spare
  have bp : 0 ≤ m.bal.bill m.o m.B := (sum_nonneg (s := (univ : Finset (Fin m.L)))
      fun _ _ => abs_nonneg _).trans (deviation m.bal m.o m.v m.ρ m.B m.cap m.small m.start m.v)
  rw [Move.toll,le_div_iff₀ l,mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) bp

theorem localBound (hj : j < p.len) (v : p.Valid j s) (r : Cell p j s)
    (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d) :
    let m := turn hj v r
    |mean m.q (fun z => phi p t x (m.next z) - phi p t x s)| ≤ d*m.toll := by
  intro m
  have h := deviation m.bal m.o m.v m.ρ m.B m.cap m.small m.start
  apply le_trans _ (mul_le_mul_of_nonneg_left (bill_le m) hd)
  by_cases e : x ∈ pool s
  · let y : pool s := ⟨x,e⟩
    have z := balance p t hj
    rw [p.amount v] at z
    let g := fun i => t (p.b j i)
    have mp := positive p hj.le
    rw [p.amount v] at mp
    have eq := expected m.q y g (credit p t j) (credit p t (j+1))
      (fun z => phi p t x (m.next z) - phi p t x s) (fun z hz => by
        refine (changeAt t hj v r z hz y).trans (congrArg (· + _) ?_)
        apply sum_congr rfl
        intro i _
        by_cases a : z i = y <;> simp [a,g]) z mp
    refine le_trans (le_of_eq (congrArg abs eq)) ?_
    exact weightedError m.q y g _ _ (bounded p t hd ht hj).1 (bounded p t hd ht hj).2
      (fun i => ht _) (h y)
  have eq (z) : phi p t x (m.next z) - phi p t x s = 0 := sub_eq_zero.mpr (idle t x hj v r z e)
  rw [show (fun z => phi p t x (m.next z) - phi p t x s) = (fun _ => (0:ℝ)) from funext eq,
    mean_const,abs_zero]
  exact mul_nonneg hd ((sum_nonneg fun _ _ => abs_nonneg _).trans (h m.v))

def safe (p : Book H k) (t : Fin k → ℝ) (x : H) (d : ℝ) (s : State k H) :=
  min d (max 0 (phi p t x s))

theorem safe_eq (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (h : j ≤ p.len) (v : p.Valid j s) :
    safe p t x d s = phi p t x s := by
  have e := v.1
  subst j
  obtain ⟨a,b⟩ := interval p t x hd ht s h v
  rw [safe,max_eq_right a,min_eq_right b]

theorem mean_sub {V : Type} [Fintype V] (p : Law V) (g h : V → ℝ) :
    mean p (fun z => g z-h z) = mean p g - mean p h := by
  simp only [mean,mul_sub,sum_sub_distrib]

variable {T : I → Finset H} (b : Budget p T) [Fintype H]
open StarStop
theorem stepBound (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (gu : b.γ ≤ 1) (hj : j < p.len) (s : State k H) :
    |mean (process pool b.pickF j s) (fun u => safe p t x d (stop b.Y b.radius put j s u)) -
      safe p t x d s| ≤ d*(b.R (j+1) - b.R j) := by
  by_cases h : b.Good j s
  · let a := (b.cert h).choose
    let m := turn h.1 h.2.1 a
    have e : b.pickF j s = some m := dif_pos h
    rw [process,e]
    simp only [Move.step,StarRun.pushmean,stop,if_neg h.2.2,put]
    have eq : mean m.q (fun z => safe p t x d (m.next z)) = mean m.q (fun z => phi p t x (m.next z)) := by
      refine sum_congr rfl fun z _ => ?_
      rcases (m.q.pos z).eq_or_lt with l|l
      · simp [← l]
      exact congrArg (_ * ·) (safe_eq t x hd ht hj ((b.liveF e).2 z l).2)
    have w := localBound t x h.1 h.2.1 a hd ht
    dsimp only at w
    rw [mean_sub,mean_const] at w
    rw [eq,safe_eq t x hd ht hj.le h.2.1]
    exact w.trans (mul_le_mul_of_nonneg_left (b.cert h).choose_spec.2.1 hd)
  simp only [process,Budget.pickF,dif_neg h,mean_pure,stop,put,ite_self,sub_self,abs_zero]
  exact mul_nonneg hd (StarRunE.rise b gu j hj)
end
end StarCredit

namespace StarCredit
open Finset StarWalk StarLocal StarFair StarClock StarState StarHost StarKernel StarEdge
open scoped Classical
noncomputable section
variable {H I V : Type} {k L : ℕ} {d : ℝ} {W : Finset H}
variable (p : Book H k) (t : Fin k → ℝ) (x : H)
variable {p} {T : I → Finset H} (b : Budget p T) [Fintype H] [Fintype I]
open StarStop StarRunF

theorem average {Ω : Type} [Fintype Ω] (p : Law Ω) (f g : Ω → ℝ) {e : ℝ}
    (bd : ∀ z, 0 < p.p z → |f z - g z| ≤ e) :
    |mean p f - mean p g| ≤ e := by
  rw [← mean_sub]
  conv_rhs => rw [← mean_const p e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  rcases (p.pos z).eq_or_lt with h|h
  · simp [← h]
  rw [abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_left (bd z h) h.le

omit [Fintype I] in
theorem telescope (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (gu : b.γ ≤ 1) (j) (hj : j ≤ p.len) :
    |mean (law b j) (fun z => safe p t x d z.1) - phi p t x p.start| ≤ d*(b.R j-b.R 0) := by
  rw [project]
  induction j with
  | zero =>
    simp only [stopped,run,mean_pure,safe_eq t x hd ht (Nat.zero_le _) p.initial,
      sub_self,abs_zero,mul_zero,le_refl]
  | succ j ih =>
    specialize ih (by omega)
    unfold stopped
    rw [evolve]
    have eq : d*(b.R (j+1)-b.R j)+d*(b.R j-b.R 0)=d*(b.R (j+1)-b.R 0) := by ring
    refine (abs_sub_le _ _ _).trans (le_trans (add_le_add ?_ ih) eq.le)
    apply average
    exact fun s _ => stepBound t x b hd ht gu hj s

theorem trim {Ω : Type} [Fintype Ω] (p : Law Ω) (F : Ω → Prop)
    (ok : 0 < mass p.p (fun z => ¬F z)) (f : Ω → ℝ) (_hd : 0 ≤ d)
    (bd : ∀ z, 0 ≤ f z ∧ f z ≤ d) :
    |mean (reject p F ok) f - mean p f| ≤ d * mass p.p F := by
  let r := reject p F ok
  have lo : 0 ≤ mean r f := sum_nonneg fun z _ => mul_nonneg (r.pos _) (bd z).1
  have hi : mean r f ≤ d := by
    conv_rhs => rw [← mean_const r d]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (bd z).2 (r.pos _)
  have bal : mass p.p (fun z => ¬F z)*mean r f =
      ∑ z, if ¬F z then p.p z*f z else 0 := by
    unfold mean
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    change _ * (((if ¬F z then p.p z else 0)/mass p.p (fun z => ¬F z))*f z) = _
    rw [← mul_assoc,mul_div_cancel₀ _ ok.ne',ite_mul,zero_mul]
  have tot : mass p.p (fun z => ¬F z) + mass p.p F = 1 := by
    have one : mass p.p (fun _ => True) = 1 := by simp [mass,p.total]
    simpa only [true_and,one] using split_mass p.p F (fun _ => True)
  have eq : mean r f - mean p f =
      ∑ z, (if F z then p.p z else 0)*(mean r f - f z) := by
    calc
      _ = mass p.p F * mean r f + (∑ z, if ¬F z then p.p z*f z else 0) - mean p f := by
        rw [← bal,← add_mul,add_comm (mass p.p F),tot,one_mul]
      _ = _ := by
        rw [mass,sum_mul,← sum_add_distrib,mean,mean,← sum_sub_distrib]
        apply sum_congr rfl
        intro z _
        by_cases u : F z <;> simp [u]; ring
  rw [show mean (reject p F ok) f - mean p f = _ from eq,mul_comm,mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro z _
  by_cases u : F z
  · rw [if_pos u,abs_mul,abs_of_nonneg (p.pos _)]
    apply mul_le_mul_of_nonneg_left _ (p.pos _)
    have a := bd z
    rw [abs_le];constructor <;> linarith
  simp [u]

def target := if x ∈ pool p.start then (∑ i ∈ p.past p.len, t i) / (pool p.start).card else 0

theorem accepted (hd : 0 ≤ d) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ d)
    (gu : b.γ ≤ 1) (hp : 0 < p.len) (sm : loss b < 1) :
    |mean (realLaw b hp sm) (fun z => earned (p.past p.len) z.1.2.2 t x) - target t x (p := p)| ≤
      d*(b.R p.len - b.R 0 + loss b) := by
  let f := fun z : StarFlow.Hist (State k H) H => safe p t x d z.1
  have eq : mean (realLaw b hp sm) (fun z => earned (p.past p.len) z.1.2.2 t x) =
      mean (realLaw b hp sm) f := by
    refine sum_congr rfl fun z _ => ?_
    rcases ((realLaw b hp sm).pos z).eq_or_lt with h|h
    · simp [← h]
    have v := (support b hp sm z h).2
    rw [show f z = _ from safe_eq t x hd ht le_rfl v,terminal p t x _ v]
  rw [eq,show target t x (p := p) = _ from (initial p t x).symm,mul_add,add_comm (d * (b.R p.len-b.R 0))]
  refine (abs_sub_le _ (mean (law b p.len) f) _).trans (add_le_add ?_ (telescope t x b hd ht gu _ le_rfl))
  exact (trim (law b p.len) (fail b) _ f hd (fun z =>
    ⟨le_min hd (le_max_left _ _),min_le_left _ _⟩)).trans (mul_le_mul_of_nonneg_left (failure b hp) hd)
end
end StarCredit

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}

open StarCredit
def wt (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) (i : Fin k) : ℝ :=
  (B ∩ H.neighborFinset i).card
def vol (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) := ∑ i ∈ B, wt H B i

theorem wtBound (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) (deg : H.maxDegree ≤ d) (i) :
    0 ≤ wt H B i ∧ wt H B i ≤ d := by
  refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ?_⟩
  exact (card_le_card inter_subset_right).trans (by
    rw [card_neighborFinset_eq_degree]
    exact (H.degree_le_maxDegree i).trans deg)

theorem paidAt (H : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (f : Fin k → Fin n) (inj : Set.InjOn f ↑B) (x) :
    earned B f (wt H B) x = ((physical H B f).degree x:ℝ) := by
  rw [← card_neighborFinset_eq_degree]
  unfold earned
  by_cases hit : ∃ i ∈ B, f i = x
  · obtain ⟨i,hi,rfl⟩ := hit
    have eq : (physical H B f).neighborFinset (f i) = (B ∩ H.neighborFinset i).image f := by
      ext y
      rw [mem_neighborFinset]
      constructor
      · rintro ⟨_,u,hu,v,hv,e,l,rfl⟩
        obtain rfl := inj hu hi l
        exact mem_image.mpr ⟨v,mem_inter.mpr ⟨hv,(H.mem_neighborFinset _ _).mpr e⟩,rfl⟩
      intro h
      obtain ⟨v,u,rfl⟩ := mem_image.mp h
      obtain ⟨hv,e⟩ := mem_inter.mp u
      have a := (H.mem_neighborFinset _ _).mp e
      exact ⟨fun eq => a.ne (inj hi hv eq),_,hi,_,hv,a,rfl,rfl⟩
    rw [sum_eq_single_of_mem i hi,if_pos rfl,eq,card_image_of_injOn (inj.mono (by exact
      show (↑(B ∩ H.neighborFinset i) : Set (Fin k)) ⊆ ↑B from fun _ h => (mem_inter.mp h).1))]
    · rfl
    intro j hj ne
    exact if_neg fun h => ne (inj hj hi h)
  push Not at hit
  have eq : (physical H B f).neighborFinset x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y h => ?_
    obtain ⟨_,u,hu,_,_,_,e,_⟩ := ((physical H B f).mem_neighborFinset _ _).mp h
    exact hit _ hu e
  rw [eq,card_empty,Nat.cast_zero]
  exact sum_eq_zero fun i hi => if_neg (hit i hi)

theorem double (H : SimpleGraph (Fin k)) (B : Finset (Fin k)) (f : Fin k → Fin n)
    (inj : Set.InjOn f ↑B) :
    vol H B = 2*((physical H B f).edgeFinset.card:ℝ) := by
  have eq : ∑ x, earned B f (wt H B) x = vol H B := by
    unfold earned
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single (f y),if_pos rfl]
    · exact fun x _ h => if_neg h.symm
    simp
  rw [← eq]
  simp only [paidAt H B f inj,← Nat.cast_sum,sum_degrees_eq_twice_card_edges]
  push_cast
  rfl

theorem loadBounds (H : SimpleGraph (Fin k)) (B : Finset (Fin k))
    (deg : H.maxDegree ≤ d) :
    0 ≤ vol H B ∧ vol H B ≤ B.card*(d:ℝ) := by
  refine ⟨sum_nonneg fun i _ => (wtBound H B deg i).1,?_⟩
  simpa [vol] using sum_le_sum (s := B) (fun i _ => (wtBound H B deg i).2)
end
end StarBridge

namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost StarTree Finset
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} (p : Book H k)

def tips (j : ℕ) : Finset (Fin k) :=
  if h : j < p.len then insert (p.b j ⟨0,p.active j h⟩) ((p.parent j).toFinset) else ∅

def flags := (range p.len).biUnion (tips p)

omit [Fintype H] in
theorem few : (flags p).card ≤ 2*p.len := by
  refine card_biUnion_le.trans ?_
  rw [mul_comm]
  apply sum_le_card_nsmul _ _ 2 (fun j hj => ?_) |>.trans
  · simp
  rw [tips,dif_pos (mem_range.mp hj)]
  apply (card_insert_le _ _).trans
  cases p.parent j <;> simp

def Covered (z : Hist (State k H) H) :=
  ∀ i l, p.E z.1.1.val i l → (z.1.2.2 l ∈ z.2 (z.1.2.2 i) ∧ z.1.2.2 i ∈ z.2 (z.1.2.2 l)) ∨
    (i ∈ flags p ∧ l ∈ flags p)

theorem logged {S : Type} {W : S → Finset H} {s : S} (t : Turn W s)
    (a : Tape t.m.L (W s)) (ha : 0 < t.m.q.p a) (i l : Fin t.m.L) (hi : 0 < i.val)
    (par : t.m.o.par i = l.val) :
    (a i).val ∈ t.piece.graph a (a l).val ∧ (a l).val ∈ t.piece.graph a (a i).val := by
  have e := (t.m.bal.support t.m.o t.m.v t.m.ρ t.m.cap t.m.small a ha).2.2 i i.isLt hi
  simp only [par,StarWalk.read,dif_pos i.isLt,dif_pos l.isLt] at e
  have w : arc t.m.o t.m.v (a l) (a i) i a := by
    simp only [arc,par,StarWalk.read,dif_pos i.isLt,dif_pos l.isLt,and_self]
  have mem : i.val ∈ indices t.m.L := mem_erase.mpr ⟨hi.ne',mem_range.mpr i.isLt⟩
  exact ⟨mem_filter.mpr ⟨mem_univ _,(a l).2,(a i).2,e,i,mem,Or.inl w⟩,
    mem_filter.mpr ⟨mem_univ _,(a i).2,(a l).2,(t.m.w.sym _ _).mp e,i,mem,Or.inr w⟩⟩
end
end StarLedger
namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost StarTree Finset
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} (p : Book H k)

theorem propagate {j : ℕ} {z : Hist (State k H) H} (old : Covered p z) (hj : j < p.len)
    (v : p.Valid j z.1) (c : Cell p j z.1) (a : Tape (p.L j) (pool z.1))
    (ha : 0 < (turn hj v c).q.p a) :
    let t : Turn pool z.1 := ⟨turn hj v c,p.active _ hj,c.dp⟩
    Covered p (joinDraw z (t.m.next a,t.piece.graph a)) := by
  intro t x y he
  change p.E (t.m.next a).1.val x y at he
  rw [(StarFair.preserve hj v c a ha).1] at he
  let g := fun x => z.2 x ∪ t.piece.graph a x
  change (place z.1 (p.b j) a y ∈ g (place z.1 (p.b j) a x) ∧
    place z.1 (p.b j) a x ∈ g (place z.1 (p.b j) a y)) ∨ _
  rcases p.cover j hj x y he with h|⟨i,l,hi,par,rfl,rfl⟩|⟨i,hi,ext,rfl⟩
  · obtain ⟨xx,yy⟩ := p.ends j hj.le x y h
    rw [oldLabel _ _ _ _ (disjoint_left.mp (p.fresh j hj) xx),
      oldLabel _ _ _ _ (disjoint_left.mp (p.fresh j hj) yy)]
    exact (old x y (by rwa [v.1])).imp (fun h =>
      ⟨mem_union_left _ h.1,mem_union_left _ h.2⟩) id
  · rw [newLabel,newLabel]
    have w := logged t a ha i l hi par
    exact Or.inl ⟨mem_union_right _ w.1,mem_union_right _ w.2⟩
  · have h : i = ⟨0,p.active j hj⟩ := Fin.ext hi
    right
    constructor <;> apply mem_biUnion.mpr <;> refine ⟨j,mem_range.mpr hj,?_⟩ <;>
      simp [tips,hj,ext,h]

variable {p} {T : I → Finset H} (b : Budget p T)

theorem history (j : ℕ) (z : Hist (State k H) H)
    (hz : 0 < (law b j).p z) : Covered p z := by
  induction j generalizing z with
  | zero =>
    simp only [law,StarFlow.Plan.paths,StarWalk.run,pureLaw] at hz
    split at hz
    · rename_i eq
      subst z
      change Covered p (p.start,fun _ => ∅)
      exact fun x y h => (p.init x y (by rwa [p.zero] at h)).elim
    exact (lt_irrefl _ hz).elim
  | succ j ih =>
    obtain ⟨s,c,hs,hc,rfl⟩ := stepWitness (law b j) ((sched b).plan.K j) joinDraw z hz
    have old := ih s hs
    unfold StarFlow.Plan.K at hc
    have ee : (sched b).plan.turn j s.1 = go b j s.1 := rfl
    rw [ee] at hc
    by_cases h : b.Good j s.1
    · let u := (b.cert h).choose
      let t : Turn pool s.1 := ⟨turn h.1 h.2.1 u,p.active j h.1,u.dp⟩
      have eq : go b j s.1 = some t := dif_pos h
      rw [eq] at hc
      obtain ⟨a,ha,rfl⟩ := StarRun.preimage t.m.q (fun a => (t.m.next a,t.piece.graph a)) c hc
      exact propagate p old h.1 h.2.1 u a ha
    have eq : go b j s.1 = none := dif_neg h
    simp only [eq,pureLaw] at hc
    split at hc
    · rename_i e
      subst c
      simpa [joinDraw] using old
    exact (lt_irrefl _ hc).elim

variable [Fintype I]
theorem acceptedTrace (hp : 0 < p.len) (sm : loss b < 1)
    (z) (hz : 0 < (realLaw b hp sm).p z) : Covered p z := by
  apply history b p.len
  have g : ¬fail b z := by
    by_contra h
    simp [realLaw,reject,h] at hz
  simp only [realLaw,reject,if_pos g] at hz
  simpa using (lt_div_iff₀ ((sub_pos.mpr sm).trans_le (survive b hp))).mp hz
end
end StarLedger

namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost StarTree Finset
open scoped Classical
noncomputable section
variable {H I : Type} [Fintype H] {k : ℕ} (p : Book H k)

open StarCredit
variable {p} {T : I → Finset H} (b : Budget p T) [Fintype I] (hp : 0 < p.len) (sm : loss b < 1)

def tagged (i : Fin k) : ℝ := if i ∈ flags p then 1 else 0
def error := b.R p.len - b.R 0 + loss b
def rate := (2:ℝ)*p.len/(pool p.start).card + error b

theorem flagBound (gu : b.γ ≤ 1) (x : H) :
    mean (realLaw b hp sm) (fun z => earned (p.past p.len) z.1.2.2 (tagged (p := p)) x) ≤
      rate b := by
  have w (i) : 0 ≤ tagged (p := p) i ∧ tagged (p := p) i ≤ 1 := by
    unfold tagged
    split <;> norm_num
  have h := (abs_le.mp (accepted (tagged (p := p)) x b zero_le_one w gu hp sm)).2
  have hh : target (tagged (p := p)) x (p := p) ≤ (2:ℝ)*p.len/(pool p.start).card := by
    unfold target tagged
    split
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_card (show ((p.past p.len).filter (· ∈ flags p)) ⊆ flags p from
        fun i hi => (mem_filter.mp hi).2)).trans (few p)
    positivity
  unfold rate error
  linarith

def inside (z : Hist (State k H) H) (x : H) (Y : Finset H) : ℝ :=
  ∑ y ∈ Y, if x ≠ y ∧ y ∈ z.2 x then 1 else 0

omit [Fintype I] in
theorem pricePos : 0 ≤ (sched b).plan.price := by
  rw [Schedule.exactPrice]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le
    (sum_nonneg fun i _ => (sched b).cp i)) (sq_nonneg _)

theorem internal (x : H) (Y : Finset H) :
    mean (realLaw b hp sm) (fun z => inside z x Y) ≤
      (Y.card:ℝ)*((sched b).plan.price/(1-loss b)) := by
  simp only [mean,inside,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  by_cases xy : x = y
  · simp only [xy,ne_eq,not_true_eq_false,false_and,if_false,mul_zero,sum_const_zero]
    exact div_nonneg (pricePos b) (sub_nonneg.mpr sm.le)
  simp only [xy,ne_eq,not_false_eq_true,true_and,mul_ite,mul_one,mul_zero]
  refine le_trans ?_ ((StarRunF.edge b hp sm x y xy).trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr sm.le)))
  · apply le_of_eq
    unfold StarEdge.mass
    apply sum_congr rfl
    intro z _
    split_ifs <;> simp_all
  split
  · exact le_rfl
  exact pricePos b

omit [Fintype H] in
theorem hit {B : Finset (Fin k)} {f : Fin k → H} {i : Fin k}
    (a : i ∈ B) (h : i ∈ flags p) (x) (e : f i = x) :
    1 ≤ earned B f (tagged (p := p)) x := by
  have u : ∀ j ∈ B, 0 ≤ (if f j = x then tagged (p := p) j else 0) := by
    intros
    unfold tagged
    split_ifs <;> norm_num
  have v := single_le_sum u a
  rw [if_pos e,tagged,if_pos h] at v
  exact v
end
end StarLedger

namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
local instance (priority := 2100) onHist {H : Type} [Fintype H] {k : ℕ} :
    Fintype (Hist (State k H) H) := inferInstance
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

def row (C : SimpleGraph (Fin n)) (x : Fin n) (Y : Finset (Fin n)) : ℝ :=
  (C.neighborFinset x ∩ Y).card

def Oriented (p : Book (Fin n) k) (G : SimpleGraph (Fin k)) (B : Finset (Fin k)) :=
  p.past p.len = B ∧ ∀ i ∈ B, ∀ j ∈ B, G.Adj i j → p.E p.len i j ∨ p.E p.len j i

omit [Fintype I] in
theorem countInside (z : Hist (State k (Fin n)) (Fin n)) (C : SimpleGraph (Fin n))
    (x : Fin n) (Y : Finset (Fin n)) (e : ∀ y, C.Adj x y → y ∈ z.2 x) :
    row C x Y ≤ inside z x Y := by
  have a : inside z x Y = ∑ y ∈ Y, if x ≠ y ∧ y ∈ z.2 x then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro y _
    split_ifs <;> rfl
  rw [a,row]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
  obtain ⟨a,c⟩ := mem_inter.mp hy
  have v := (C.mem_neighborFinset _ _).mp a
  exact mem_filter.mpr ⟨c,v.ne,e _ v⟩

theorem rowBound (deg : G.maxDegree ≤ d) (o : Oriented p G B)
    (z) (hz : 0 < (realLaw b hp sm).p z) (x : Fin n) (Y : Finset (Fin n)) :
    row (physical G B z.1.2.2) x Y ≤ inside z x Y +
      d * earned (p.past p.len) z.1.2.2 (tagged (p := p)) x := by
  have v := (StarRunF.support b hp sm z hz).2
  have inj := v.2.1
  rw [o.1] at inj ⊢
  by_cases h : ∃ i ∈ B, i ∈ flags p ∧ z.1.2.2 i = x
  · obtain ⟨i,a,l,r⟩ := h
    have c : row (physical G B z.1.2.2) x Y ≤ d := by
      refine Nat.cast_le.mpr ((card_le_card inter_subset_left).trans ?_)
      rw [card_neighborFinset_eq_degree]
      exact physicalDegree G B _ inj deg x
    have w : 0 ≤ inside z x Y := sum_nonneg fun _ _ => by split <;> norm_num
    exact c.trans (le_add_of_nonneg_of_le w (le_mul_of_one_le_right (Nat.cast_nonneg _) (hit a l _ r)))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => by unfold tagged; split_ifs <;> norm_num))
  apply countInside
  rintro y ⟨_,i,hi,j,hj,e,rfl,rfl⟩
  have tr := acceptedTrace b hp sm z hz
  unfold Covered at tr
  rw [v.1] at tr
  rcases o.2 i hi j hj e with a|a
  · exact ((tr i j a).resolve_right fun u => h ⟨i,hi,u.1,rfl⟩).1
  exact ((tr j i a).resolve_right fun u => h ⟨i,hi,u.2,rfl⟩).2

theorem rows (gu : b.γ ≤ 1) (deg : G.maxDegree ≤ d) (o : Oriented p G B)
    (x : Fin n) (Y : Finset (Fin n)) :
    mean (realLaw b hp sm) (fun z => row (physical G B z.1.2.2) x Y) ≤
      (Y.card:ℝ)*((sched b).plan.price/(1-loss b)) + d*rate b := by
  refine le_trans ?_ (add_le_add (internal b hp sm x Y)
    (mul_le_mul_of_nonneg_left (flagBound b hp sm gu x) (Nat.cast_nonneg d)))
  rw [mean,mean,mean,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rcases ((realLaw b hp sm).pos z).eq_or_lt with e|e
  · simp [← e]
  rw [mul_left_comm (d:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (rowBound b hp sm deg o z e x Y) e.le

theorem degrees (gu : b.γ ≤ 1) (deg : G.maxDegree ≤ d) (o : Oriented p G B)
    (x : Fin n) :
    |mean (realLaw b hp sm) (fun z => ((physical G B z.1.2.2).degree x:ℝ)) -
      (if x ∈ pool p.start then vol G B/(pool p.start).card else 0)| ≤ d*error b := by
  have a := accepted (wt G B) x b (Nat.cast_nonneg _) (wtBound G B deg) gu hp sm
  unfold target at a
  rw [o.1] at a
  refine le_trans (le_of_eq ?_) a
  congr 2
  apply sum_congr rfl
  intro z _
  rcases ((realLaw b hp sm).pos z).eq_or_lt with e|e
  · simp [← e]
  have inj := (StarRunF.support b hp sm z e).2.2.1
  rw [o.1] at inj
  exact congrArg ((realLaw b hp sm).p z * ·) (paidAt G B _ inj x).symm
  unfold StarBridge.vol
  split_ifs <;> rfl
end
end StarLedger

namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
open StarSum StarFive StarConvert StarDebit StarRates
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

variable {β γ α g u D : ℝ} {K R : ℕ}

def tariff (d K : ℕ) (β γ α g u D N M m : ℝ) :=
  Real.exp ((scale β/(M-1))^2 + 4*(1+width d K/(α*N))*(3*g)) *
    (2*m/D + (2*d*scale β*M*(3*g)+2*m*errRate (u+5*g) β γ D)) / M^2

omit [Fintype I] in
theorem totals (p : Book (Fin n) k) : ∑ j ∈ range p.len, count p j ≤ (p.past p.len).card := by
  suffices h : ∀ i ≤ p.len, ∑ j ∈ range i, count p j ≤ (p.past i).card from h _ le_rfl
  intro i
  induction i with
  | zero => simp [p.empty]
  | succ i ih =>
    intro hi
    rw [sum_range_succ,p.add i hi,Nat.cast_add]
    exact add_le_add (ih (Nat.le_of_succ_le hi)) (Nat.cast_le.mpr (Nat.sub_le _ _))

omit [Fintype I] in
theorem charged (d K : ℕ) (reg : Regime β γ α g u D)
    (up : b.R p.len ≤ 5*g) (z : b.R 0 = 2*g) (a : b.γ = γ) (c : b.β = β)
    (v : b.D = D) (w : b.u = u) (m : b.B = 5*g) (l : b.c = width d K/(α*size (Fin n))) :
    priceBound b d ≤ tariff d K β γ α g u D (size (Fin n)) (pool p.start).card
      (p.past p.len).card := by
  have ap := reg.ap
  have bp := reg.bp
  have gp := reg.gp
  obtain ⟨x,_⟩ := card_pos.mp (Nat.zero_lt_of_lt p.room)
  have uv : 0 ≤ u := (abs_nonneg _).trans ((b.degree x).trans_eq w)
  have dp : 0 < D := by linarith [reg.low,reg.gap]
  have h : 0 ≤ u+5*g := by linarith [reg.gap]
  have e : 0 ≤ errRate (u+5*g) β γ D := by unfold errRate; positivity
  have r : b.R p.len - b.R 0 ≤ 3*g := by linarith
  have sc : 0 ≤ scale β := by unfold scale;positivity
  have ww : 0 ≤ width d K := by unfold width;positivity
  unfold priceBound initRisk StarRunF.extra penalty tariff
  have left : p.left 0 = (pool p.start).card := by simp [Book.left,p.empty]
  rw [left,c,l,v,w,m,a]
  simp only [size,Fintype.card_coe]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans (b := Real.exp _ * (2*((p.past p.len).card:ℝ)/D + (2*d*scale β*(pool p.start).card*(3*g) + 2*(p.past p.len).card*errRate (u+5*g) β γ D))) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ?_
  · exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (totals p) (by norm_num)) dp.le)
      (add_le_add (mul_le_mul_of_nonneg_left r (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (totals p) (by norm_num)) e))
  apply mul_le_mul_of_nonneg_right
  · exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by positivity)))
  have := reg.gap
  positivity
end
end StarLedger

namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
open StarSum StarFive StarConvert StarDebit StarRates
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

variable {β γ α g u D : ℝ} {K R : ℕ}

local instance (priority := 2100) onLabels {H : Type} [Fintype H] {k : ℕ} :
    Fintype (Hist (State k H) H) := onHist

omit [Fintype I] in
theorem orientation {f : ℕ → Fin k} {y : ℕ → ℕ} {q : ℕ} (u : Listing G B B.card f y)
    (full : (range B.card).image f = B) (a : Calendar y d K (range B.card) (q+1))
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (v : Fin n)
    (fit : B.card ≤ k) (room : B.card < W.card) :
    Oriented (realBook a u.inj J W v fit room) G B := by
  let c := realBook a u.inj J W v fit room
  have edge (i j : ℕ) (ij : i < j) (jl : j < B.card) (h : G.Adj (f i) (f j)) :
      c.E c.len (f i) (f j) := by
    have z := ((u.parent j jl (by omega)).2 i ij).mp h
    exact ⟨j,by change j ∈ a.past (q+1);rw [a.finish];exact mem_range.mpr jl,
      by omega,congrArg f z.symm,rfl⟩
  constructor
  · change (a.past (q+1)).image f = B
    rwa [a.finish]
  intro x hx z hz h
  rw [← full] at hx hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  rcases lt_trichotomy i j with lt|l|lt
  · exact Or.inl (edge i j lt (mem_range.mp hj) h)
  · exact (h.ne (congrArg f l)).elim
  exact Or.inr (edge j i lt (mem_range.mp hi) h.symm)

def labels := StarRun.push (realLaw b hp sm) (fun z => z.1.2.2)

theorem good (o : Oriented p G B) (f) (hf : 0 < (labels b hp sm).p f) :
    Placed G B p.J (pool p.start) f := by
  obtain ⟨z,hz,rfl⟩ := StarRun.preimage _ _ _ hf
  have v := (StarRunF.support b hp sm z hz).2
  have land (i) (hi : i ∈ B) : i ∈ p.past p.len := by rwa [o.1]
  refine ⟨fun i hi j hj => v.2.1 (land i hi) (land j hj),
    fun i hi => v.2.2.2.2.2.1 _ (land i hi),?_⟩
  intro i hi j hj h
  rcases o.2 i hi j hj h with e|e
  · exact v.2.2.2.2.2.2 i j e
  exact (b.sym _ _).mp (v.2.2.2.2.2.2 j i e)

def delta (g N : ℝ) := 3*g + 1/(4*N^2)
def exterior (d K : ℕ) (g N M m : ℝ) :=
  (d:ℝ)*(2*(m/K+1)/M + delta g N)

def resourced (B : Finset (Fin k)) (f : Fin k → Fin n)
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (t : ℝ) :=
  ∃ U : Finset (Fin n), U ⊆ W ∧ Disjoint U (B.image f) ∧
    ∀ x y, t ≤ ((U ∩ (J x ∩ J y)).card:ℝ)

theorem spare (o : Oriented p G B) (f) (hf : 0 < (labels b hp sm).p f)
    (ref : b.ref = (fun i => frac univ (sets p T i))) (high : b.R p.len ≤ 5*g)
    (code : ∀ x y, 3/2*γ+5*g ≤ frac univ (p.J x ∩ p.J y)) (gp : 0 < γ)
    (room : α*n ≤ ((pool p.start).card:ℝ)-B.card) :
    resourced B f p.J (pool p.start) (3/2*γ*(α*n)) := by
  obtain ⟨z,hz,rfl⟩ := StarRun.preimage _ _ _ hf
  obtain ⟨tr,v⟩ := StarRunF.support b hp sm z hz
  have ok := (b.validF _ le_rfl _ tr).2
  refine ⟨pool z.1,v.2.2.2.2.1,disjoint_left.mpr ?_,?_⟩
  · intro y hy t
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    exact v.2.2.1 i (by rwa [o.1]) hy
  intro x y
  let i : Tests (Fin n) I := .inl (.inr (x,y))
  have d : |b.Y i z.1| < b.radius z.1 := lt_of_not_ge (fun h => ok ⟨i,h⟩)
  change |frac (pool z.1) (sets p T i) - b.ref i| < b.R z.1.1.val at d
  have e : sets p T i = p.J x ∩ p.J y := by
    ext l
    simp only [sets,i,Sum.elim_inl,test,mem_inter]
  rw [ref,v.1] at d
  simp only [e] at d
  have val := v.2.2.2.1
  rw [o.1] at val
  have room' : α*n ≤ ((pool z.1).card:ℝ) := by
    have cnt : ((pool z.1).card:ℝ) + B.card = (pool p.start).card := by exact_mod_cast val
    linarith
  have pp : (0:ℝ) < (pool z.1).card := by
    have h := p.room
    rw [o.1] at h
    exact_mod_cast (show 0 < (pool z.1).card by omega)
  have low : 3/2*γ ≤ frac (pool z.1) (p.J x ∩ p.J y) := by
    linarith only [code x y,(abs_lt.mp d).1,high]
  unfold frac at low
  rw [le_div_iff₀ pp] at low
  refine (mul_le_mul_of_nonneg_left room' (by positivity : 0 ≤ 3/2*γ)).trans (low.trans_eq ?_)
  congr 2
  ext i
  simp only [mem_inter]

def mark (D : Finset (Fin k)) (i : Fin k) : ℝ := if i ∈ D then 1 else 0

theorem marked (o : Oriented p G B) (gu : b.γ ≤ 1)
    (D : Finset (Fin k)) (x : Fin n) :
    mean (labels b hp sm) (fun f => earned B f (mark D) x) ≤
      (D.card:ℝ)/(pool p.start).card + error b := by
  have w (i) : 0 ≤ mark D i ∧ mark D i ≤ 1 := by unfold mark;split <;> norm_num
  have h := (abs_le.mp (accepted (mark D) x b zero_le_one w gu hp sm)).2
  have hh : target (mark D) x (p := p) ≤ (D.card:ℝ)/(pool p.start).card := by
    unfold target mark
    split
    · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card fun _ hi => (mem_filter.mp hi).2)
    positivity
  unfold labels error
  rw [StarRun.pushmean,← o.1]
  linarith
theorem ordinaryPlus (tree : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (deg : G.maxDegree ≤ d) (hd : 1 ≤ d) (kp : 2 ≤ K)
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (T : I → Finset (Fin n))
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : (n:ℝ)-W.card ≤ g*n) (space : α*n ≤ (W.card:ℝ)-B.card)
    (lists : Fintype.card I ≤ n^2) :
    ∃ P : Law (Fin k → Fin n), (∀ f, 0 < P.p f → Placed G B J W f) ∧
      (∀ f, 0 < P.p f → resourced B f J W (3/2*γ*(α*n))) ∧
      (∀ D x, mean P (fun f => earned B f (mark D) x) ≤ (D.card:ℝ)/W.card + delta g n) ∧
      (∀ x, |mean P (fun f => ((physical G B f).degree x:ℝ)) -
        (if x ∈ W then StarBridge.vol G B/W.card else 0)| ≤ d*delta g n) ∧
      ∀ x Y, mean P (fun f => row (physical G B f) x Y) ≤
        (Y.card:ℝ)*(tariff d K β γ α g u D n W.card B.card / (1-1/(4*(n:ℝ)^2))) +
          exterior d K g n W.card B.card := by
  obtain ⟨f,y,q,li,full,⟨a⟩,few⟩ := program tree lk ne deg K
  have fit : B.card ≤ k := by simpa using card_le_univ B
  have room : B.card < W.card := by exact_mod_cast (show (B.card:ℝ) < W.card by linarith [num.size])
  obtain ⟨v,_⟩ := card_pos.mp (Nat.zero_lt_of_lt room)
  let c := realBook a li.inj J W v fit room
  have orie : Oriented c G B := orientation li full a J W v fit room
  have eq : size (Fin n) = (n:ℝ) := by simp [size]
  have fs : Fit c d K α := realFit G B li deg a J W v fit room α (by rwa [eq]) few
  obtain ⟨z,ref,r,r0,wg,wb,wd,wu,wh,wc,t⟩ := fine c T fs reg (by rwa [eq] : Numeric d K R β γ α g 3 (size (Fin n)))
    (by rwa [eq]) sym high (by
      intro x y
      refine (co x y).trans (le_of_eq ?_)
      apply congrArg (frac univ)
      ext i
      simp only [mem_inter]
      rfl) (by rw [eq];exact exc) (by simpa using lists)
  rw [eq] at t
  have err : loss z < 1/(4*(n:ℝ)^2) := t
  have nn : (1:ℝ) ≤ n := by
    exact_mod_cast (Nat.zero_lt_of_lt room).trans_le (by simpa using card_le_univ W : W.card ≤ n)
  have sm0 : 1/(4*(n:ℝ)^2) < 1 := by rw [div_lt_one (by positivity)];nlinarith
  have sm := err.trans sm0
  have gu := wg.trans_le reg.gu
  have pr := (StarRunF.actual li deg a J W v fit room z gu hd kp).trans
    (charged z d K reg r r0 wg wb wd wu wh wc)
  rw [eq,orie.1] at pr
  have cost : error z ≤ delta g n := by unfold error delta;linarith
  refine ⟨labels z fs.pos sm,good z fs.pos sm orie,?_,?_,?_,?_⟩
  · exact fun _ hf => spare z fs.pos sm orie _ hf ref r co reg.gp space
  · exact fun D x => (marked z fs.pos sm orie gu D x).trans (add_le_add le_rfl cost)
  · intro x
    unfold labels
    rw [StarRun.pushmean]
    exact (degrees z fs.pos sm gu deg orie x).trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))
  intro x Y
  unfold labels
  rw [StarRun.pushmean]
  refine (rows z fs.pos sm gu deg orie x Y).trans (add_le_add
    (mul_le_mul_of_nonneg_left (div_le_div₀ ((pricePos z).trans pr) pr (sub_pos.mpr sm0)
      (sub_le_sub_left err.le 1)) (Nat.cast_nonneg _)) ?_)
  have qle : (c.len:ℝ) ≤ (B.card:ℝ)/K+1 := by
    change ((q+1:ℕ):ℝ) ≤ _
    push_cast
    refine add_le_add_left ?_ _
    rw [le_div_iff₀ (show (0:ℝ) < K by exact_mod_cast (show 0 < K by omega))]
    exact_mod_cast few.le
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left qle (by norm_num)) (Nat.cast_nonneg _)) cost) (Nat.cast_nonneg _)
end
end StarLedger

namespace StarLedger
open StarFlow StarWalk StarState StarStop StarClock StarFair StarRunF StarLocal StarHost Finset
open StarCredit StarBridge StarBud StarLink SimpleGraph
open scoped Classical
noncomputable section
open StarSum StarFive StarConvert StarDebit StarRates
variable {n k d : ℕ} {I : Type} [Fintype I] {T : I → Finset (Fin n)}
    {p : Book (Fin n) k} (b : Budget p T) (hp : 0 < p.len) (sm : loss b < 1)
    {G : SimpleGraph (Fin k)} {B : Finset (Fin k)}

variable {β γ α g u D : ℝ} {K R : ℕ}



theorem ordinary (tree : G.IsTree) (lk : Linked G B) (ne : B.Nonempty)
    (deg : G.maxDegree ≤ d) (hd : 1 ≤ d) (kp : 2 ≤ K)
    (J : Fin n → Finset (Fin n)) (W : Finset (Fin n)) (T : I → Finset (Fin n))
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : (n:ℝ)-W.card ≤ g*n) (space : α*n ≤ (W.card:ℝ)-B.card)
    (lists : Fintype.card I ≤ n^2) :
    ∃ P : Law (Fin k → Fin n), (∀ f, 0 < P.p f → Placed G B J W f) ∧
      (∀ x, |mean P (fun f => ((physical G B f).degree x:ℝ)) -
        (if x ∈ W then StarBridge.vol G B/W.card else 0)| ≤ d*delta g n) ∧
      ∀ x Y, mean P (fun f => row (physical G B f) x Y) ≤
        (Y.card:ℝ)*(tariff d K β γ α g u D n W.card B.card / (1-1/(4*(n:ℝ)^2))) +
          exterior d K g n W.card B.card := by
  obtain ⟨p,ok,_,_,e,a⟩ := ordinaryPlus tree lk ne deg hd kp J W T reg num many sym high co exc space lists
  exact ⟨p,ok,e,a⟩
end
end StarLedger

namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)

def down (v : Fin k) (t : ℕ) : Finset (Fin k) :=
  match t with
  | 0 => {v}
  | t+1 => insert v (((G.neighborFinset v).filter fun i => s.l v + 1 = s.l i).biUnion
      (fun i => down i t))

theorem root (v : Fin k) (t : ℕ) : v ∈ down s v t := by cases t <;> simp [down]

theorem below (t : ℕ) {v u : Fin k} (a : G.Adj v u) (h : s.l v + 1 = s.l u) :
    down s u t ⊆ down s v (t+1) := by
  rw [down]
  exact fun _ e => mem_insert_of_mem (mem_biUnion.mpr
    ⟨u,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,h⟩,e⟩)

theorem size (deg : G.maxDegree ≤ d) (v : Fin k) (t : ℕ) :
    (down s v t).card ≤ (d+1)^t := by
  induction t generalizing v with
  | zero => simp [down]
  | succ t ih =>
    let A := (G.neighborFinset v).filter fun i => s.l v + 1 = s.l i
    have sm : A.card ≤ d := (card_filter_le _ _).trans (by
      rw [card_neighborFinset_eq_degree];exact (G.degree_le_maxDegree _).trans deg)
    have e := sum_le_sum (s := A) (fun i _ => ih i)
    rw [sum_const,smul_eq_mul] at e
    rw [down,pow_succ]
    refine (card_insert_le _ _).trans (le_trans (b := d*(d+1)^t+1) ?_ ?_)
    · exact Nat.add_le_add_right (card_biUnion_le.trans (e.trans (Nat.mul_le_mul_right _ sm))) 1
    nlinarith [show 0 < (d+1)^t by positivity]

theorem heights (t : ℕ) (u) (hu : u ∈ down s v t) :
    s.l v ≤ s.l u ∧ ∀ {y} (r : Levels G y), r.l u ≤ r.l v + t := by
  induction t generalizing v with
  | zero =>
    simp only [down,mem_singleton] at hu
    simp [hu]
  | succ t ih =>
    rw [down] at hu
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨le_rfl,fun r => Nat.le_add_right _ _⟩
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
    obtain ⟨adj,e⟩ := mem_filter.mp hi
    have p := ih h
    refine ⟨by omega,fun r => ?_⟩
    have := p.2 r
    have := r.grad v i ((G.mem_neighborFinset _ _).mp adj)
    omega

theorem border (t : ℕ) (mx : ∀ i, s.l i ≤ s.l v + t)
    {i j : Fin k} (hi : i ∈ down s v t) (hj : j ∉ down s v t) (e : G.Adj i j) :
    i = v ∧ s.l j + 1 = s.l v := by
  induction t generalizing v with
  | zero =>
    simp only [down,mem_singleton] at hi
    subst i
    have := s.grad v j e
    have := mx j
    omega
  | succ t ih =>
    rw [down] at hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨rfl,(s.grad i j e).resolve_left (fun z => hj (below s t e z (root s _ _)))⟩
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp h
    obtain ⟨a,b⟩ := mem_filter.mp hl
    have adj := (G.mem_neighborFinset _ _).mp a
    obtain ⟨rfl,z⟩ := ih (fun u => by have := mx u;omega) h (fun u => hj (below s t adj b u))
    obtain ⟨w,_,_,uniq⟩ := s.down i (by omega)
    have eq := (uniq j e z).trans (uniq v adj.symm b).symm
    exact (hj (eq.symm ▸ root s _ _)).elim
end
end StarTwig

namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)

structure Tip (G : SimpleGraph (Fin k)) (d : ℕ) where
  B : Finset (Fin k)
  c : Fin k
  a : Fin k
  v : Fin k
  r : Fin k
  bud : Bud G c a
  va : G.Adj a v
  vr : G.Adj v r
  small : B.card ≤ (d+1)^3
  vin : v ∈ B
  ain : a ∈ B
  out : r ∉ B
  sub : cut G c a ⊆ B
  stay : a ∉ cut G c a ∧ v ∉ cut G c a
  only : ∀ i ∈ B, ∀ j ∉ B, G.Adj i j → i = v ∧ j = r
  near : ∀ {y} (u : Levels G y), ∀ i ∈ B, u.l i ≤ u.l v + 3

theorem deepEnd (s : Levels G x) (deg : G.maxDegree ≤ d) :
    ∃ t : Tip G d, ∀ i ∈ t.B, 4 ≤ s.l i := by
  obtain ⟨z,hz⟩ := s.tall
  obtain ⟨y,_,hy⟩ := exists_max_image univ s.l ⟨z,mem_univ _⟩
  have hi := hz.trans (hy _ (mem_univ z))
  obtain ⟨c,e,w,_⟩ := s.down y (by omega)
  obtain ⟨a,b,r,h⟩ := s.down c (by omega)
  obtain ⟨v,p,q,_⟩ := s.down a (by omega)
  obtain ⟨l,f,g,o⟩ := s.down v (by omega)
  have bud : Bud G c a := by
    refine ⟨b,⟨y,e.symm,by intro eq;subst a;omega⟩,?_⟩
    intro i ci ia j ij
    have eq := (s.grad c i ci).resolve_right (fun t => ia (h i ci t))
    have m := hy _ (mem_univ j)
    obtain ⟨u,_,_,unique⟩ := s.down i (by omega)
    exact (unique j ij (by have := s.grad i j ij;omega)).trans (unique c ci.symm eq).symm
  have a1 := below s 2 p.symm q
  have a2 := below s 1 b.symm r
  have sub : cut G c a ⊆ down s v 3 := by
    intro i hx
    apply a1;apply a2
    rcases mem_insert.mp hx with rfl|u
    · exact root s _ _
    obtain ⟨ne,adj⟩ := StarBud.mem.mp u
    exact below s 0 adj ((s.grad c i adj).resolve_right
      (fun t => ne (h i adj t))) (root s _ _)
  have outside : l ∉ down s v 3 := fun h => by have := (heights s 3 l h).1;omega
  have stay : v ∉ cut G c a := by
    intro hh
    rcases mem_insert.mp hh with u|u
    · rw [u] at q;omega
    have := s.grad c v (StarBud.mem.mp u).2
    omega
  have mx (i) : s.l i ≤ s.l v+3 := by have := hy i (mem_univ _);omega
  refine ⟨⟨down s v 3,c,a,v,l,bud,p,f,size s deg v 3,root s _ _,a1 (root s _ _),outside,sub,
    ⟨by simp [cut,b.ne.symm,leaves],stay⟩,?_,fun u i hi => (heights s 3 i hi).2 u⟩,?_⟩
  · intro i hi j hj adj
    obtain ⟨e,t⟩ := border s 3 mx hi hj adj
    exact ⟨e,o j (e ▸ adj) t⟩
  intro i u
  have := (heights s 3 i (v := v) u).1
  omega

theorem both (tree : G.IsTree) (deg : G.maxDegree ≤ d) (big : (d+1)^7 < k) :
    ∃ a b : Tip G d, Disjoint a.B b.B ∧ a.r ∉ b.B ∧ b.r ∉ a.B ∧
      ∀ i ∈ a.B, ∀ j ∈ b.B, ¬G.Adj i j := by
  obtain ⟨x⟩ := tree.connected.nonempty
  obtain ⟨u⟩ := levels tree deg big x
  obtain ⟨a,_⟩ := deepEnd u deg
  obtain ⟨s⟩ := levels tree deg big a.v
  obtain ⟨b,high⟩ := deepEnd s deg
  have z := s.start
  have dis : Disjoint a.B b.B := disjoint_left.mpr fun i h t =>
    by have := a.near s i h;have := high i t;omega
  have out : a.r ∉ b.B := fun h => by have := high a.r h;have := s.grad _ _ a.vr;omega
  have no (i) (hi : i ∈ a.B) (j) (hj : j ∈ b.B) (e : G.Adj i j) : False :=
    out ((a.only _ hi j (disjoint_right.mp dis hj) e).2 ▸ hj)
  exact ⟨a,b,dis,out,fun h => no _ h _ b.vin b.vr.symm,no⟩
end
end StarTwig

namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
theorem Tip.remove {B : Finset (Fin k)} (b : Tip G d) (link : Linked G B) :
    Linked G (B \ b.B) := by
  intro H sub i hi j hj
  let f := fun y => if y ∈ b.B then b.r else y
  have lift (s) (hs : s ∈ B) (v) (hv : v ∈ B) (e : G.Adj s v) :
      H.Reachable (f s) (f v) := by
    by_cases u : s ∈ b.B
    · by_cases w : v ∈ b.B
      · simp [f,u,w]
      simp [f,u,(b.only _ u _ w e).2]
    by_cases w : v ∈ b.B
    · simp [f,w,(b.only _ w _ u e.symm).2]
    simp only [f,if_neg u,if_neg w]
    exact (sub _ (mem_sdiff.mpr ⟨hs,u⟩) _ (mem_sdiff.mpr ⟨hv,w⟩) e).reachable
  let J : SimpleGraph (Fin k) := SimpleGraph.mk (fun x y => x ≠ y ∧ H.Reachable (f x) (f y))
    (by constructor;intro x y h;exact ⟨h.1.symm,h.2.symm⟩) (by constructor;intro x;exact fun h => h.1 rfl)
  have tr {v w} (p : J.Walk v w) : H.Reachable (f v) (f w) := by
    induction p with
    | nil => exact .rfl
    | cons e _ ih => exact e.2.trans ih
  obtain ⟨p⟩ := link J (fun s hs v hv e => ⟨e.ne,lift s hs v hv e⟩)
    i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  simpa [f,(mem_sdiff.mp hi).2,(mem_sdiff.mp hj).2] using tr p
end
end StarTwig
namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)

structure Patch (G : SimpleGraph (Fin k)) (d : ℕ) (B A : Finset (Fin k))
    (u v r w z h : Fin k) : Prop where
  sub : A ⊆ B
  linked : Linked G A
  full : Linked G B
  first : r ∈ A ∧ G.Adj r v ∧ v ∈ B \ A ∧ G.Adj v u ∧ u ∈ B \ insert v A
  second : h ∈ A ∧ G.Adj h z ∧ z ∈ B \ insert u (insert v A) ∧
    G.Adj z w ∧ w ∈ B \ insert z (insert u (insert v A))
  small : (B \ A).card ≤ 2*(d+1)^3
  boundary : ∀ i ∈ B \ A, ∀ j ∈ A, G.Adj i j → j = r ∨ j = h

def centerBody (a b : Tip G d) := (univ \ a.B) \ b.B

theorem patch (tree : G.IsTree) (a b : Tip G d) (sep : Disjoint a.B b.B)
    (ar : a.r ∉ b.B) (br : b.r ∉ a.B)
    {B : Finset (Fin k)} (lk : Linked G B) (sub : centerBody a b ⊆ B)
    (u : a.a ∈ B) (v : a.v ∈ B) (w : b.a ∈ B) (z : b.v ∈ B) :
    Patch G d B (centerBody a b) a.a a.v a.r b.a b.v b.r := by
  let A := centerBody a b
  have na {i} (hi : i ∈ a.B) : i ∉ A := fun e => (mem_sdiff.mp (mem_sdiff.mp e).1).2 hi
  have nb {i} (hi : i ∈ b.B) : i ∉ A := fun e => (mem_sdiff.mp e).2 hi
  have outside : B \ A ⊆ a.B ∪ b.B := by
    intro i e
    by_contra h
    exact (mem_sdiff.mp e).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun t => h (mem_union_left _ t)⟩,
      fun t => h (mem_union_right _ t)⟩)
  have cross {i j} (hi : i ∈ b.B) (hj : j ∈ a.B) : i ≠ j :=
    fun e => disjoint_left.mp sep hj (e ▸ hi)
  refine ⟨sub,b.remove (a.remove (wholeLink tree)),lk,⟨?_,a.vr.symm,mem_sdiff.mpr ⟨v,na a.vin⟩,
    a.va.symm,mem_sdiff.mpr ⟨u,?_⟩⟩,⟨?_,b.vr.symm,mem_sdiff.mpr ⟨z,?_⟩,b.va.symm,
    mem_sdiff.mpr ⟨w,?_⟩⟩,?_,?_⟩
  · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,a.out⟩,ar⟩
  · simp [a.va.ne];exact na a.ain
  · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,br⟩,b.out⟩
  · simp [cross b.vin a.ain,cross b.vin a.vin];exact nb b.vin
  · simp [b.va.ne,cross b.ain a.ain,cross b.ain a.vin];exact nb b.ain
  · rw [two_mul]
    exact (card_le_card outside).trans ((card_union_le _ _).trans (Nat.add_le_add a.small b.small))
  intro i hi j hj e
  rcases mem_union.mp (outside hi) with t|t
  · exact Or.inl (a.only i t j (mem_sdiff.mp (mem_sdiff.mp hj).1).2 e).2
  exact Or.inr (b.only i t j (mem_sdiff.mp hj).2 e).2
end
end StarTwig

namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}

def Held (G : SimpleGraph (Fin k)) (J : Fin n → Finset (Fin n)) (W : Finset (Fin n))
    (A S : Finset (Fin k)) (a w : Fin k) (X Y : Fin n) (f : Fin k → Fin n) (m : ℕ) :=
  ∃ p : Law (Fin k → Fin n), Spread p (S \ A) a w m ∧ ∀ g, 0 < p.p g →
    Placed G S J W g ∧ g a = X ∧ g w = Y ∧ ∀ i ∈ A, g i = f i

structure Buffer (A B : Finset (Fin k)) (f : Fin k → Fin n) (J : Fin n → Finset (Fin n))
    (U W : Finset (Fin n)) (m : ℕ) : Prop where
  pos : 0 < m
  sub : U ⊆ W
  clear : Disjoint U (A.image f)
  rich : ∀ x y, (B \ A).card + m ≤ (U ∩ (J x ∩ J y)).card

theorem addOne (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (buf : Buffer A B f J U W m) (ok : Held G J W A S a w X Y f m)
    (asub : A ⊆ S) (sub : S ⊆ B) (ha : a ∈ S) (hw : w ∈ S) (out : v ∉ S)
    (l i : Fin k) (few : ∀ j ∈ S, G.Adj j v → j = l ∨ j = i) :
    Held G J W A (insert v S) a w X Y f m := by
  obtain ⟨p,sp,live⟩ := ok
  let L := fun g : Fin k → Fin n => U ∩ (J (g l) ∩ J (g i))
  let choices := fun g => L g \ (S \ A).image g
  have room (g) (_ : 0 < p.p g) : m ≤ (choices g).card := by
    have a : (L g).card ≤ (choices g).card + ((S \ A).image g).card := card_le_card_sdiff_add_card
    have e : ((S \ A).image g).card ≤ (B \ A).card :=
      card_image_le.trans (card_le_card (sdiff_subset_sdiff sub Subset.rfl))
    have u : (B \ A).card + m ≤ (L g).card := buf.rich _ _
    omega
  obtain ⟨q,h,supp⟩ := grow (v := v) sp buf.pos choices room X
  have va : v ∉ A := fun u => out (asub u)
  have eq : insert v S \ A = insert v (S \ A) := by
    ext j
    by_cases e : j = v
    · simp [e,va]
    simp [e]
  refine ⟨q,eq.symm ▸ h,?_⟩
  intro t ht
  obtain ⟨g,x,hg,hx,rfl⟩ := supp t ht
  obtain ⟨pg,u,y,old⟩ := live g hg
  obtain ⟨ch,ne⟩ := mem_sdiff.mp hx
  have fr : x ∉ S.image g := by
    intro hit
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hit
    by_cases a : b ∈ A
    · exact disjoint_left.mp buf.clear (mem_inter.mp ch).1 (mem_image.mpr ⟨b,a,(old b a).symm⟩)
    exact ne (mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,a⟩,rfl⟩)
  obtain ⟨p',o⟩ := insertAt sym pg v out (L g) (inter_subset_left.trans buf.sub) x ch (by
      let _ : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
      intro t
      obtain ⟨i,hi,h⟩ := mem_image.mp t
      exact fr (@Finset.mem_image _ _ (instDecidableEqFin n) _ _ _ |>.mpr ⟨i,hi,h⟩))
    (fun j hj e => by
      rcases few j hj e with rfl|rfl
      · exact fun _ t => (mem_inter.mp (mem_inter.mp t).2).1
      exact fun _ t => (mem_inter.mp (mem_inter.mp t).2).2)
  exact ⟨p',(o a ha).trans u,(o w hw).trans y,fun i hi => (o i (asub hi)).trans (old i hi)⟩

theorem finish (tree : G.IsTree) (lk : Linked G B) (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (buf : Buffer A B f J U W m) (ok : Held G J W A S a w X Y f m)
    (asub : A ⊆ S) (sub : S ⊆ B) (ha : a ∈ S) (hw : w ∈ S) (conn : Linked G S) :
    Held G J W A B a w X Y f m := by
  suffices t : ∀ i : ℕ, ∀ S, (B \ S).card ≤ i → Held G J W A S a w X Y f m →
      A ⊆ S → S ⊆ B → a ∈ S → w ∈ S → Linked G S → Held G J W A B a w X Y f m from
    t _ S le_rfl ok asub sub ha hw conn
  intro i
  induction i with
  | zero =>
    intro D le q _ s _ _ _
    have eq := Subset.antisymm s (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (B \ D).card = 0)))
    rwa [← eq]
  | succ i ih =>
    intro D le q a0 s u v l
    by_cases eq : D = B
    · rwa [← eq]
    obtain ⟨p,hp,b,hb,e⟩ := StarFive.within lk ⟨a,u⟩ s eq
    obtain ⟨bb,bd⟩ := mem_sdiff.mp hb
    apply ih (insert b D) _ (addOne sym buf q a0 s u v bd p p
      (fun _ hx adj => Or.inl (unique_old tree l hp bd e _ hx adj)))
      (a0.trans (subset_insert _ _)) (insert_subset bb s)
      (mem_insert_of_mem u) (mem_insert_of_mem v) (link_step l hp e)
    have eq : B \ insert b D = (B \ D).erase b := by ext; simp;tauto
    rw [eq,card_erase_of_mem hb]
    omega
end
end StarTwig

namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}

theorem pin {H : Type} {L : H → Finset H} {D : Finset H} (sym : ∀ x y, y ∈ L x ↔ x ∈ L y)
    {g : Fin k → H} (pg : Placed G S L D g) (out : a ∉ S)
    (iso : ∀ i ∈ S, ¬G.Adj i a) (t : H) (ht : t ∈ D) (fr : ∀ i ∈ S, g i ≠ t) :
    Placed G (insert a S) L D (Function.update g a t) ∧
      ∀ y ∈ S, Function.update g a t y = g y :=
  insertAt sym pg _ out D Subset.rfl t ht
    (fun h => by obtain ⟨i,hi,e⟩ := mem_image.mp h;exact fr i hi e)
    (fun i hi h => (iso i hi h).elim)

theorem seed (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (pg : Placed G A J W f) (oa : a ∉ A) (ow : w ∉ insert a A)
    (ia : ∀ i ∈ A, ¬G.Adj i a) (iw : ∀ i ∈ insert a A, ¬G.Adj i w)
    (hx : X ∈ W) (hy : Y ∈ W) (ne : X ≠ Y) (free : ∀ i ∈ A, f i ≠ X ∧ f i ≠ Y) :
    Held G J W A (insert w (insert a A)) a w X Y f m := by
  obtain ⟨p,u⟩ := pin sym pg oa ia X hx (fun i hi => (free i hi).1)
  let g := Function.update f a X
  have fresh (i) (hi : i ∈ insert a A) : g i ≠ Y := by
    rcases mem_insert.mp hi with rfl|h
    · simpa [g] using ne
    exact fun e => (free i h).2 ((u i h).symm.trans e)
  obtain ⟨q,v⟩ := pin sym p ow iw Y hy fresh
  let l := Function.update g w Y
  refine ⟨pureLaw l,?_,?_⟩
  · intro D sub da dw j
    have eq : D = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro x h
      obtain ⟨b,out⟩ := mem_sdiff.mp (sub h)
      rcases mem_insert.mp b with e|t
      · exact dw (e ▸ h)
      rcases mem_insert.mp t with e|t
      · exact da (e ▸ h)
      exact out t)
    simpa only [eq,card_empty,pow_zero,StarEdge.mass,matchOn,notMem_empty,IsEmpty.forall_iff,
      implies_true,if_true] using (pureLaw l).total.le
  intro h ph
  have eq : l = h := by by_contra e;simp [pureLaw,e] at ph
  subst h
  exact ⟨q,(v _ (mem_insert_self _ _)).trans (Function.update_self _ _ _),
    Function.update_self _ _ _,fun i hi => (v i (mem_insert_of_mem hi)).trans (u i hi)⟩

theorem repair (tree : G.IsTree) (p : Patch G d B A a v r w z h)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (pg : Placed G A J W f) (hx : X ∈ W) (hy : Y ∈ W) (ne : X ≠ Y)
    (free : ∀ i ∈ A, f i ≠ X ∧ f i ≠ Y)
    (buf : Buffer A B f J U W m) :
    Held G J W A B a w X Y f m := by
  obtain ⟨hr,rv,bv,va,ba⟩ := p.first
  obtain ⟨hh,hz,bz,zw,bw⟩ := p.second
  obtain ⟨vB,vo⟩ := mem_sdiff.mp bv
  obtain ⟨aB,ao⟩ := mem_sdiff.mp ba
  obtain ⟨zB,zo⟩ := mem_sdiff.mp bz
  obtain ⟨wB,wo⟩ := mem_sdiff.mp bw
  have l1 := link_step p.linked hr rv
  have l2 := link_step l1 (mem_insert_self _ _) va
  have h2 : h ∈ insert a (insert v A) := mem_insert_of_mem (mem_insert_of_mem hh)
  have l3 := link_step l2 h2 hz
  have l4 := link_step l3 (mem_insert_self _ _) zw
  have iso (i) (hi : i ∈ A) (e : G.Adj i a) : False :=
    vo ((unique_old tree l1 (mem_insert_self _ _) ao va i (mem_insert_of_mem hi) e) ▸ hi)
  have wi (i) (hi : i ∈ insert a (insert v A)) (e : G.Adj i w) : False :=
    zo ((unique_old tree l3 (mem_insert_self _ _) wo zw i (mem_insert_of_mem hi) e) ▸ hi)
  simp only [mem_insert,not_or] at ao zo wo
  have s : insert a A ⊆ insert a (insert v A) := insert_subset_insert a (subset_insert _ _)
  have ini := seed (m := m) sym pg ao.2 (by simp [wo]) iso (fun i hi => wi i (s hi)) hx hy ne free
  have f1 := addOne sym buf ini (by grind) (by have := p.sub;grind) (by simp) (by simp)
    (v := v) (by simp [vo,Ne.symm ao.1,Ne.symm wo.2.2.1]) r a (by
      intro i hi e
      rcases mem_insert.mp hi with rfl|u
      · exact (wi v (by simp) e.symm).elim
      rcases mem_insert.mp u with rfl|u
      · exact Or.inr rfl
      exact Or.inl (unique_old tree p.linked hr vo rv _ u e))
  rw [insert_comm v w,insert_comm v a] at f1
  have f2 := addOne sym buf f1 (by grind) (by have := p.sub;grind) (by simp) (by simp)
    (v := z) (by simp [zo,Ne.symm wo.1]) h w (by
      intro i hi e
      rcases mem_insert.mp hi with rfl|u
      · exact Or.inr rfl
      exact Or.inl (unique_old tree l2 h2 (by simp [zo]) hz _ u e))
  rw [insert_comm z w] at f2
  exact finish tree p.full sym buf f2 (by grind) (by have := p.sub;grind) (by simp) (by simp) l4
end
end StarTwig

namespace StarChoice
open StarWalk StarStop Finset Real
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] (p : Law V) {t c : ℝ}

omit [Fintype I] in
theorem compare (f g : V → ℝ) (le : ∀ v, 0 < p.p v → f v ≤ g v) :
    mean p f ≤ mean p g := by
  apply sum_le_sum
  intro v _
  rcases (p.pos v).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (le v e) e.le

omit [Fintype I] in
theorem select (f : V → ℝ) : ∃ v, 0 < p.p v ∧ f v ≤ mean p f := by
  by_contra! h
  obtain ⟨x,hx⟩ := positive_term p.p (by rw [p.total];norm_num)
  have u : mean p (fun _ => mean p f) < mean p f := by
    apply sum_lt_sum
    · intro v _
      rcases (p.pos v).eq_or_lt with e|e
      · simp [← e]
      exact (mul_lt_mul_of_pos_left (h v e) e).le
    exact ⟨x,mem_univ _,mul_lt_mul_of_pos_left (h x hx) hx⟩
  rw [mean_const] at u
  exact lt_irrefl _ u

omit [Fintype I] in
theorem day (f : V → ℝ) (s : ℝ) (ht : 0 < t) (hc : 0 < c)
    (av : mean p f ≤ s)
    (diff : ∀ x, 0 < p.p x → ∀ y, 0 < p.p y → f x - f y ≤ c) :
    mean p (fun v => exp (t*f v)) ≤ exp (t*s)*exp ((t*c)^2/2) := by
  have z : mean p (fun v => f v - mean p f) = 0 := by
    unfold mean
    simp only [mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,sub_self]
  have b (v) (hv : 0 < p.p v) : |f v - mean p f| ≤ c := by
    have l := compare p (fun _ => f v-c) f (fun y hy => by linarith [diff v hv y hy])
    have r := compare p f (fun _ => f v+c) (fun y hy => by linarith [diff y hy v hv])
    rw [mean_const] at l r
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine le_trans ?_ (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left av ht.le))
    (hoeffding p _ t c hc z b) (sum_nonneg fun v _ => mul_nonneg (p.pos v) (exp_pos _).le) (exp_pos _).le)
  conv_rhs => rhs; rw [mean]
  rw [mean, mul_sum]
  exact sum_le_sum fun v _ => by
    rw [mul_left_comm,← exp_add,show t*mean p f+t*(f v-mean p f) = t*f v by ring]

def energy (t : ℝ) (s : I → ℝ) := ∑ i, exp (t*s i)

theorem choose (s : I → ℝ) (f : V → I → ℝ) (ht : 0 < t) (hc : 0 < c)
    (av : ∀ i, mean p (fun v => f v i) ≤ s i)
    (diff : ∀ i x, 0 < p.p x → ∀ y, 0 < p.p y → f x i - f y i ≤ c) :
    ∃ v, 0 < p.p v ∧ energy t (f v) ≤ energy t s*exp ((t*c)^2/2) := by
  obtain ⟨v,hv,e⟩ := select p (fun v => energy t (f v))
  refine ⟨v,hv,e.trans ?_⟩
  simp only [mean,energy,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun i _ => day p _ _ ht hc (av i) (diff i)

variable {A : ℝ} {n : ℕ}
def Safe (I : Type) [Fintype I] (n : ℕ) (c t A : ℝ) :=
  (Fintype.card I : ℝ)*exp (n*((t*c)^2/2)) < exp (t*A)

omit [Fintype V] in
theorem bound (ht : 0 < t) (budget : Safe I n c t A)
    (s : I → ℝ) (e : energy t s ≤ (Fintype.card I:ℝ)*exp (n*((t*c)^2/2))) (i) :
    s i < A := by
  exact (mul_lt_mul_iff_right₀ ht).mp (exp_lt_exp.mp
    (((single_le_sum (f := fun j => exp (t*s j)) (fun _ _ => (exp_pos _).le)
      (mem_univ i)).trans e).trans_lt budget))

omit [Fintype V] in
theorem azuma (hc : 0 < c) (ha : 0 < A) (hn : 0 < n)
    (small : (Fintype.card I:ℝ)*exp (-(A^2)/(2*n*c^2)) < 1) :
    Safe I n c (A/(n*c^2)) A := by
  unfold Safe
  rw [← div_lt_one (exp_pos _),mul_div_assoc,← exp_sub]
  rwa [show (n:ℝ)*((A/(n*c^2)*c)^2/2) - A/(n*c^2)*A = -(A^2)/(2*n*c^2) by field_simp; ring]
end
end StarChoice


namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
open StarLedger StarCredit StarChoice StarBridge
variable {g : Fin k → Fin n} {p : Law (Fin k → Fin n)}

def seen (S : Finset (Fin k)) (g : Fin k → Fin n) (x : Fin n) : ℝ :=
  if x ∈ S.image g then 1 else 0

def pinFee (X Y x : Fin n) : ℝ := if x = X ∨ x = Y then 1 else 0

theorem added (sp : Spread p S a w m)
    (fixed : ∀ g, 0 < p.p g → g a = X ∧ g w = Y) (x : Fin n) :
    mean p (fun g => seen S g x) ≤ pinFee X Y x + (S.card:ℝ)/m := by
  unfold pinFee
  split
  · refine (compare p _ (fun _ => 1) (fun y _ => by unfold seen;split <;> norm_num)).trans ?_
    rw [mean_const];exact le_add_of_nonneg_right (by positivity)
  rename_i ne
  rw [zero_add]
  let e := fun (i : Fin k) (g : Fin k → Fin n) => if g i = x then (1:ℝ) else 0
  have u (i) (hi : i ∈ S) : mean p (e i) ≤ 1/(m:ℝ) := by
    by_cases o : i ∈ ({a,w} : Finset (Fin k))
    · refine (compare p _ (fun _ => 0) ?_).trans (by rw [mean_const];positivity)
      intro g hg
      refine le_of_eq (if_neg ?_)
      intro eq
      rcases mem_insert.mp o with rfl|l
      · exact ne (Or.inl (eq.symm.trans (fixed g hg).1))
      rw [mem_singleton.mp l] at eq
      exact ne (Or.inr (eq.symm.trans (fixed g hg).2))
    have z := point sp i hi o x
    rw [mass_mean] at z
    exact (compare p _ _ (fun y _ => by unfold e;split_ifs <;> simp)).trans z
  refine (compare p _ (fun g => ∑ i ∈ S, e i g) ?_).trans ?_
  · intro g _
    have pos (i) (_ : i ∈ S) : 0 ≤ e i g := by unfold e;split <;> norm_num
    unfold seen
    split
    · rename_i h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact (show (1:ℝ) = e i g from (if_pos eq).symm).trans_le (single_le_sum pos hi)
    exact sum_nonneg pos
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum u).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_one_div])

theorem account (pt : Patch G d B A a v r w z h) (deg : G.maxDegree ≤ d)
    (inj : Set.InjOn g ↑B) (old : ∀ i ∈ A, g i = f i) (x : Fin n) (Y : Finset (Fin n)) :
    row (physical G A f) x Y ≤ row (physical G B g) x Y ∧
    row (physical G B g) x Y ≤ row (physical G A f) x Y +
      d*(seen (B \ A) g x + earned A f (mark {r,h}) x) := by
  constructor
  · refine Nat.cast_le.mpr (card_le_card fun y u => ?_)
    obtain ⟨t,l⟩ := mem_inter.mp u
    obtain ⟨ne,i,hi,j,hj,e,u,v⟩ := (mem_neighborFinset _ _ _).mp t
    exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨ne,i,pt.sub hi,j,pt.sub hj,e,
      (old _ hi).trans u,(old _ hj).trans v⟩,l⟩
  have ep (i) (_ : i ∈ A) : 0 ≤ if f i = x then mark {r,h} i else 0 := by
    unfold mark
    split_ifs <;> norm_num
  have ee : earned A f (mark {r,h}) x = ∑ i ∈ A, if f i = x then mark {r,h} i else 0 := by
    apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [ee]
  have sp : 0 ≤ seen (B \ A) g x := by unfold seen;split <;> norm_num
  have cap : row (physical G B g) x Y ≤ d :=
    Nat.cast_le.mpr ((card_le_card inter_subset_left).trans
      ((card_neighborFinset_eq_degree _ _).trans_le (StarLink.physicalDegree _ _ _ inj deg _)))
  by_cases c : 1 ≤ seen (B \ A) g x + (∑ i ∈ A, if f i = x then mark {r,h} i else 0)
  · exact cap.trans (le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) c))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (Nat.cast_nonneg _) (add_nonneg sp (sum_nonneg ep)))
  refine Nat.cast_le.mpr (card_le_card fun y u => ?_)
  obtain ⟨t,l⟩ := mem_inter.mp u
  obtain ⟨ne,i,hi,j,hj,e,u,yj⟩ := (mem_neighborFinset _ _ _).mp t
  have ia : i ∈ A := by
    by_contra o
    apply c
    exact le_add_of_le_of_nonneg (le_of_eq (if_pos
      (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,o⟩,u⟩)).symm) (sum_nonneg ep)
  have ja : j ∈ A := by
    by_contra o
    have mark' : i ∈ ({r,h} : Finset _) := by
      simpa using pt.boundary j (mem_sdiff.mpr ⟨hj,o⟩) i ia e.symm
    have single := single_le_sum ep ia
    rw [if_pos ((old i ia).symm.trans u),mark,if_pos mark'] at single
    exact c (le_add_of_nonneg_of_le sp single)
  exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ⟨ne,i,ia,j,ja,e,
    (old _ ia).symm.trans u,(old _ ja).symm.trans yj⟩,l⟩
end
end StarTwig

namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
open StarLedger StarCredit StarChoice StarBridge
variable {g : Fin k → Fin n} {p : Law (Fin k → Fin n)}

def surcharge (d m : ℕ) (l : ℕ) (X Y x : Fin n) (E : ℝ) :=
  d*(pinFee X Y x + (l:ℝ)/m + E)

theorem fuse (pt : Patch G d B A a v r w z h) (deg : G.maxDegree ≤ d)
    (law : ∀ f, 0 < p.p f → Held G J W A B a w X Y f m)
    {E : ℝ} (parents : ∀ x, mean p (fun f => earned A f (mark {r,h}) x) ≤ E) :
    ∃ q : Law (Fin k → Fin n), (∀ g, 0 < q.p g → Placed G B J W g ∧ g a = X ∧ g w = Y) ∧
      ∀ x D, let lo := mean p (fun f => row (physical G A f) x D)
             let hi := mean q (fun g => row (physical G B g) x D)
             lo ≤ hi ∧ hi ≤ lo + surcharge d m (B \ A).card X Y x E := by
  let K := fun f => if e : 0 < p.p f then (law f e).choose else pureLaw f
  have spec (f) (hf : 0 < p.p f) : Spread (K f) (B \ A) a w m ∧
      ∀ g, 0 < (K f).p g → Placed G B J W g ∧ g a = X ∧ g w = Y ∧ ∀ i ∈ A, g i = f i := by
    rw [show K f = _ from dif_pos hf]
    exact (law f hf).choose_spec
  refine ⟨StarWalk.advance p K (fun _ g => g),?_,?_⟩
  · intro g hg
    obtain ⟨u,b,e,l,rfl⟩ := StarFlow.stepWitness p K (fun _ y => y) g hg
    obtain ⟨t,i,j,_⟩ := (spec u e).2 b l
    exact ⟨t,i,j⟩
  intro x D
  dsimp only
  rw [transition]
  let l := fun f => row (physical G A f) x D
  let t := fun g => row (physical G B g) x D
  let M := fun f => earned A f (mark {r,h}) x
  let R := pinFee X Y x + ((B \ A).card:ℝ)/m
  constructor
  · refine compare p _ _ (fun f hf => ?_)
    rw [← mean_const (K f) (row (physical G A f) x D)]
    apply StarChoice.compare
    intro g hg
    obtain ⟨good,_,_,old⟩ := (spec f hf).2 g hg
    exact (account pt deg good.inj old x D).1
  have up (f) (hf : 0 < p.p f) :
      mean (K f) t ≤ l f + (d:ℝ)*(R + M f) := by
    have v : mean (K f) (fun g => seen (B \ A) g x) ≤ R :=
      added (spec f hf).1 (fun g hg => by
        obtain ⟨_,u,v,_⟩ := (spec f hf).2 g hg
        exact ⟨u,v⟩) x
    refine (compare (K f) t (fun g => l f + d*(seen (B \ A) g x + M f)) ?_).trans ?_
    · intro g hg
      obtain ⟨good,_,_,old⟩ := (spec f hf).2 g hg
      exact (account pt deg good.inj old x D).2
    rw [show mean (K f) (fun g => l f + d*(seen (B \ A) g x + M f)) =
        l f + d*(mean (K f) (fun g => seen (B \ A) g x) + M f) by
          simp only [mean,mul_add,sum_add_distrib,← sum_mul,Law.total,one_mul]
          rw [mul_sum];simp only [mul_left_comm]]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add v le_rfl) (Nat.cast_nonneg _))
  refine (compare p _ _ up).trans ?_
  change mean p (fun f => l f + d*(R+M f)) ≤ mean p l + d*(R+E)
  rw [show mean p (fun f => l f + d*(R+M f)) = mean p l + d*(R+mean p M) by
    simp only [mean,mul_add,sum_add_distrib,← sum_mul,Law.total,one_mul]
    rw [mul_sum];simp only [mul_left_comm]]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (parents x)) (Nat.cast_nonneg _))
end
end StarTwig

namespace StarTwig
open StarBud StarFive Finset SimpleGraph
open scoped Classical
noncomputable section
variable {k n d : ℕ} {G : SimpleGraph (Fin k)} {x v : Fin k} (s : Levels G x)
open StarPins StarWalk StarEdge
variable {a w r h z : Fin k} {A B S : Finset (Fin k)}
    {J : Fin n → Finset (Fin n)} {W U : Finset (Fin n)}
    {X Y : Fin n} {f : Fin k → Fin n} {m : ℕ}
open StarLedger StarCredit StarChoice StarBridge
variable {g : Fin k → Fin n} {p : Law (Fin k → Fin n)}

open StarHost StarSum StarLocal

def charge (d m : ℕ) (l : ℕ) (X Y x : Fin n) (M g N : ℝ) :=
  surcharge d m l X Y x (2/M+delta g N)

def target (G : SimpleGraph (Fin k)) (A : Finset (Fin k)) (P : Finset (Fin n)) (x : Fin n) :=
  if x ∈ P then StarBridge.vol G A/P.card else 0

theorem owner (tree : G.IsTree) (pt : Patch G d B A a v r w z h)
    (deg : G.maxDegree ≤ d) (hd : 1 ≤ d)
    (J : Fin n → Finset (Fin n)) (W P : Finset (Fin n))
    (hx : X ∈ W) (hy : Y ∈ W) (ne : X ≠ Y) (sub : P ⊆ W) (px : X ∉ P) (py : Y ∉ P)
    {K R : ℕ} {β γ α g u D : ℝ} (kp : 2 ≤ K)
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (sym : ∀ x y, y ∈ J x ↔ x ∈ J y)
    (high : ∀ x, |frac univ (J x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J x ∩ J y))
    (exc : (n:ℝ)-P.card ≤ g*n) (space : α*n ≤ (P.card:ℝ)-A.card)
    (mp : 0 < m) (extra : ((B \ A).card:ℝ)+m ≤ 3/2*γ*(α*n)) :
    ∃ q : Law (Fin k → Fin n), (∀ l, 0 < q.p l → Placed G B J W l ∧ l a = X ∧ l w = Y) ∧
      (∀ x, let y := mean q (fun l => ((physical G B l).degree x:ℝ))
            target G A P x - d*delta g n ≤ y ∧
            y ≤ target G A P x + d*delta g n + charge d m (B \ A).card X Y x P.card g n) ∧
      ∀ x F, mean q (fun l => row (physical G B l) x F) ≤
        (F.card:ℝ)*(StarLedger.tariff d K β γ α g u D n P.card A.card / (1-1/(4*(n:ℝ)^2))) +
          exterior d K g n P.card A.card + charge d m (B \ A).card X Y x P.card g n := by
  obtain ⟨p,ok,res,marks,me,rows⟩ := ordinaryPlus (I := Empty) tree pt.linked
    ⟨r,pt.first.1⟩ deg hd kp J P (fun _ => ∅) reg num many sym high co exc space (by simp)
  have law (f) (hf : 0 < p.p f) : Held G J W A B a w X Y f m := by
    obtain ⟨U,s,t,e⟩ := res f hf
    have u := ok f hf
    exact repair tree pt sym ⟨u.inj,fun i hi => sub (u.inside i hi),u.edges⟩ hx hy ne
      (fun i hi => ⟨fun eq => px (eq ▸ u.inside i hi),fun eq => py (eq ▸ u.inside i hi)⟩)
      (U := U) ⟨mp,s.trans sub,t,fun x y => by exact_mod_cast extra.trans (e x y)⟩
  have parents (x) : mean p (fun f => earned A f (mark {r,h}) x) ≤ 2/(P.card:ℝ)+delta g n := by
    refine (marks {r,h} x).trans (add_le_add (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) le_rfl)
    exact_mod_cast (card_insert_le r ({h} : Finset _)).trans (by simp)
  obtain ⟨q,u,lift⟩ := fuse pt deg law parents
  refine ⟨q,u,?_,fun x F => (lift x F).2.trans (add_le_add (rows x F) le_rfl)⟩
  intro x
  have e := lift x univ
  simp only [row,inter_univ,card_neighborFinset_eq_degree] at e
  have l := abs_le.mp (me x)
  unfold target charge
  dsimp only
  constructor <;> linarith only [e.1,e.2,l.1,l.2]
end
end StarTwig

namespace StarTrack
open StarChoice Finset SimpleGraph StarWalk StarLedger
open scoped Classical
noncomputable section
variable {n d : ℕ} {J C : SimpleGraph (Fin n)} {V : Type} [Fintype V]

def common (J : SimpleGraph (Fin n)) (x y : Fin n) := J.neighborFinset x ∩ J.neighborFinset y
def joint (J : SimpleGraph (Fin n)) (x y : Fin n) : ℝ := (common J x y).card
def val (J : SimpleGraph (Fin n)) (x : Fin n) : ℝ := J.degree x

theorem remove (h : C ≤ J) (x : Fin n) : val (J \ C) x = val J x - val C x := by
  have e : (C.neighborFinset x) ⊆ J.neighborFinset x := by
    intro y hy
    exact (J.mem_neighborFinset _ _).mpr (h ((C.mem_neighborFinset _ _).mp hy))
  have t := card_sdiff_add_card_eq_card e
  rw [← neighborFinset_sdiff,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree] at t
  apply eq_sub_iff_add_eq.mpr
  unfold val
  norm_cast
  convert t using 2
  congr 1
  exact Subsingleton.elim _ _

theorem pair (J C : SimpleGraph (Fin n)) (x y) :
    joint J x y - row C x (common J x y) - row C y (common J x y) ≤ joint (J \ C) x y ∧
    joint (J \ C) x y ≤ joint J x y := by
  let A := common J x y
  let L := C.neighborFinset x ∩ A
  let R := C.neighborFinset y ∩ A
  have e : common (J \ C) x y = A \ (L ∪ R) := by
    ext z
    simp only [common,neighborFinset_sdiff,mem_inter,mem_sdiff,mem_union,L,R,A]
    tauto
  unfold joint
  rw [e]
  constructor
  · have lo : (A \ (L ∪ R)).card + (L.card + R.card) ≥ A.card :=
      (card_le_card_sdiff_add_card (s := A) (t := L ∪ R)).trans (Nat.add_le_add_left (card_union_le _ _) _)
    have b : (A.card:ℝ) ≤ (A \ (L ∪ R)).card + ((L.card:ℝ) + R.card) := by exact_mod_cast lo
    change (A.card:ℝ) - L.card - R.card ≤ _
    linarith
  exact Nat.cast_le.mpr (card_le_card sdiff_subset)

theorem dropBound (h : ∀ x, val C x ≤ d) (J : SimpleGraph (Fin n)) (x y) :
    joint J x y - joint (J \ C) x y ≤ 2*d := by
  have w (z) : row C z (common J x y) ≤ d := by
    refine le_trans ?_ (h z)
    exact Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq (card_neighborFinset_eq_degree _ _))
  linarith [(pair J C x y).1,w x,w y]

theorem expectedPair (p : Law V) (J : SimpleGraph (Fin n)) (C : V → SimpleGraph (Fin n))
    {π : ℝ} {r : Fin n → ℝ} (h : ∀ x Y, mean p (fun v => row (C v) x Y) ≤ (Y.card:ℝ)*π+r x) (x y) :
    (1-2*π)*joint J x y - (r x + r y) ≤ mean p (fun v => joint (J \ C v) x y) := by
  have a := compare p (fun v => joint J x y - row (C v) x (common J x y) -
    row (C v) y (common J x y)) _ (fun v _ => (pair J (C v) x y).1)
  have l := h x (common J x y)
  have u := h y (common J x y)
  simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul] at a
  unfold mean at l u ⊢
  unfold joint at *
  linarith only [a,l,u]
end
end StarTrack

namespace StarTrack
open StarChoice Finset SimpleGraph StarWalk StarLedger
open scoped Classical
noncomputable section
variable {n d : ℕ} {J C : SimpleGraph (Fin n)} {V : Type} [Fintype V]

structure Guide (n : ℕ) where
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  h : Fin n → ℝ
  w : ℝ
  pos : 0 < w

abbrev Test (n : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)

def score (a : Guide n) (J : SimpleGraph (Fin n)) : Test n → ℝ
  | .inl (.inl x) => a.lo x - val J x
  | .inl (.inr x) => val J x - a.hi x
  | .inr (x,y) => a.h x + a.h y - joint J x y / a.w

def Within (a : Guide n) (J : SimpleGraph (Fin n)) (A : ℝ) :=
  (∀ x, a.lo x - A < val J x ∧ val J x < a.hi x + A) ∧
  ∀ x y, (a.h x + a.h y-A)*a.w < joint J x y

theorem within {a : Guide n} {A : ℝ} (h : ∀ i, score a J i < A) : Within a J A := by
  constructor
  · intro x
    have l := h (.inl (.inl x))
    have u := h (.inl (.inr x))
    simp only [score] at l u
    constructor <;> linarith
  intro x y
  rw [← lt_div_iff₀ a.pos]
  have e := h (.inr (x,y))
  simp only [score] at e
  linarith

structure Step (a b : Guide n) (J : SimpleGraph (Fin n))
    (C : V → SimpleGraph (Fin n)) (p : Law V) (c : ℝ) : Prop where
  small : ∀ v, 0 < p.p v → C v ≤ J
  range : ∀ v, 0 < p.p v → ∀ x, val (C v) x ≤ c ∧ 2*val (C v) x ≤ c*b.w
  deg : ∀ x, a.hi x - b.hi x ≤ mean p (fun v => val (C v) x) ∧
    mean p (fun v => val (C v) x) ≤ a.lo x - b.lo x
  rows : ∃ (π : ℝ) (r : Fin n → ℝ), b.w ≤ a.w*(1-2*π) ∧ (∀ x, (a.h x-b.h x)*b.w ≥ r x) ∧
    ∀ x Y, mean p (fun v => row (C v) x Y) ≤ (Y.card:ℝ)*π+r x

variable {a b : Guide n} {c : ℝ} {F : V → SimpleGraph (Fin n)} {p : Law V}
    (w : Step a b J F p c)
include w

theorem Step.expected (i : Test n) :
    mean p (fun v => score b (J \ F v) i) ≤ score a J i := by
  rcases i with (x|x)|⟨x,y⟩
  · refine (compare p _ (fun v => b.lo x - val J x + val (F v) x)
      (fun v hv => by rw [score,remove (w.small v hv)];linarith)).trans ?_
    simp only [mean,mul_add,sum_add_distrib,← sum_mul,p.total,one_mul,score]
    have u := (w.deg x).2
    unfold mean at u
    linarith
  · refine (compare p _ (fun v => val J x - b.hi x - val (F v) x)
      (fun v hv => by rw [score,remove (w.small v hv)];linarith)).trans ?_
    simp only [mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,score]
    have u := (w.deg x).1
    unfold mean at u
    linarith
  obtain ⟨π,r,scale,fee,h⟩ := w.rows
  have g := expectedPair p J F h x y
  have z : joint J x y / a.w * b.w ≤ (1-2*π)*joint J x y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ a.pos]
    convert mul_le_mul_of_nonneg_left scale (show 0 ≤ joint J x y from Nat.cast_nonneg _) using 1
    ring
  simp only [score,mean,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,← mul_div_assoc]
  rw [sub_le_comm]
  conv_rhs => simp only [div_eq_mul_inv,← sum_mul]; rw [← div_eq_mul_inv]
  rw [le_div_iff₀ b.pos]
  unfold mean at g
  linarith only [g,z,fee x,fee y]

theorem Step.diff (i : Test n) (v) (hv : 0 < p.p v) (u) (hu : 0 < p.p u) :
    score b (J \ F v) i - score b (J \ F u) i ≤ c := by
  rcases i with (x|x)|⟨x,y⟩
  · rw [score,score,remove (w.small v hv),remove (w.small u hu)]
    linarith [(w.range v hv x).1,show 0 ≤ val (F u) x from Nat.cast_nonneg _]
  · rw [score,score,remove (w.small v hv),remove (w.small u hu)]
    linarith [(w.range u hu x).1,show 0 ≤ val (F v) x from Nat.cast_nonneg _]
  have z (l) : 2*row (F v) l (common J x y) ≤ c*b.w := by
    refine le_trans ?_ (w.range v hv l).2
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq (card_neighborFinset_eq_degree _ _)))
      (by norm_num)
  simp only [score,sub_sub_sub_cancel_left,← sub_div]
  rw [div_le_iff₀ b.pos]
  linarith [z x,z y,(pair J (F v) x y).1,(pair J (F u) x y).2]
end
end StarTrack

namespace StarTrack
open StarChoice Finset SimpleGraph StarWalk StarLedger
open scoped Classical
noncomputable section
variable {n d : ℕ} {J C : SimpleGraph (Fin n)} {V : Type} [Fintype V]

open Real

def Ready (a b : Guide n) (J : SimpleGraph (Fin n))
    (work : SimpleGraph (Fin n) → Prop) (c : ℝ) :=
  ∃ (V : Type) (_ : Fintype V) (F : V → SimpleGraph (Fin n)) (p : Law V),
    Step a b J F p c ∧ ∀ v, 0 < p.p v → work (F v)

theorem path {r : ℕ} (a : ℕ → Guide n) (J : SimpleGraph (Fin n))
    (job : ℕ → SimpleGraph (Fin n) → Prop)
    {c t A : ℝ} (hc : 0 < c) (ht : 0 < t) (budget : Safe (Test n) r c t A)
    (start : ∀ i, score (a 0) J i ≤ 0)
    (step : ∀ j < r, ∀ H : ℕ → SimpleGraph (Fin n), H 0 = J →
      (∀ i < j, ∃ C, job i C ∧ C ≤ H i ∧ H (i+1) = H i \ C) →
      Within (a j) (H j) A → Ready (a j) (a (j+1)) (H j) (job j) c) :
    ∃ H : ℕ → SimpleGraph (Fin n), H 0 = J ∧ (∀ j ≤ r, Within (a j) (H j) A) ∧
      ∀ j < r, ∃ C, job j C ∧ C ≤ H j ∧ H (j+1) = H j \ C := by
  let M := fun j : ℕ => (Fintype.card (Test n):ℝ)*exp (j*((t*c)^2/2))
  have stay (j : ℕ) (hj : j ≤ r) (D) (e : energy t (score (a j) D) ≤ M j) :
      Within (a j) D A := by
    apply within
    refine StarChoice.bound ht budget _ (e.trans ?_)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj) (by positivity))) (Nat.cast_nonneg _)
  have reach (k : ℕ) (hk : k ≤ r) :
      ∃ H : ℕ → SimpleGraph (Fin n), H 0 = J ∧ (∀ j ≤ k, Within (a j) (H j) A) ∧
        (∀ j < k, ∃ C, job j C ∧ C ≤ H j ∧ H (j+1) = H j \ C) ∧ energy t (score (a k) (H k)) ≤ M k := by
    induction k with
    | zero =>
      have e : energy t (score (a 0) J) ≤ M 0 := by
        have h := sum_le_sum (s := univ) (fun i _ => exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos ht.le (start i)))
        simpa [energy,M] using h
      refine ⟨fun _ => J,rfl,?_,fun _ hj => (Nat.not_lt_zero _ hj).elim,e⟩
      intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact stay 0 hk J e
    | succ k ih =>
      obtain ⟨H,z,hist,acts,e⟩ := ih (by omega)
      obtain ⟨V,inst,F,p,w,ok⟩ := step k hk H z acts (hist k le_rfl)
      obtain ⟨v,hv,he⟩ := StarChoice.choose p (score (a k) (H k))
        (fun v => score (a (k+1)) (H k \ F v)) ht hc w.expected w.diff
      let D := H k \ F v
      have next : energy t (score (a (k+1)) D) ≤ M (k+1) := by
        refine he.trans ((mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq ?_)
        simp only [M,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add,mul_assoc]
      let H' := Function.update H (k+1) D
      have old (i : ℕ) (hi : i ≤ k) : H' i = H i := Function.update_of_ne (by omega) _ _
      have new : H' (k+1) = D := Function.update_self _ _ _
      refine ⟨H',(old 0 (by omega)).trans z,?_,?_,by rw [new];exact next⟩
      · intro j hj
        rcases hj.eq_or_lt with rfl|lt
        · rw [new];exact stay _ hk D next
        rw [old j (by omega)]
        exact hist j (by omega)
      intro j hj
      rw [old j (by omega)]
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|lt
      · exact ⟨F v,ok v hv,w.small v hv,new⟩
      rw [old _ lt]
      exact acts j lt
  obtain ⟨H,z,l,u,_⟩ := reach r le_rfl
  exact ⟨H,z,l,u⟩
end
end StarTrack

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}

def demand (S : Finset ℕ) := ∑ j ∈ S, (j-1)
def deficit (S : Finset ℕ) (n : ℕ) : ℝ := ((n.choose 2 - demand S : ℕ) : ℝ)/n.choose 2

theorem capacity (n : ℕ) :
    ∑ k ∈ range (n+1), (k-1) = n.choose 2 ∧ 2*n.choose 2 = n*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : n.choose 1 = n := Nat.choose_one_right n
    rw [sum_range_succ,Nat.choose_succ_succ,ih.1,e,Nat.add_sub_cancel]
    constructor
    · exact Nat.add_comm _ _
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith [ih.2]

theorem feasible (sub : S ⊆ Icc 2 n) : demand S ≤ n.choose 2 := by
  rw [← (capacity n).1]
  exact sum_le_sum_of_subset (fun x h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (sub h)).2))

theorem normalize (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n) :
    2*(demand S:ℝ)/n = (1-deficit S n)*(n-1) := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have u : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have z : 2*(n.choose 2:ℝ) = n*((n:ℝ)-1) := by
    have w := congrArg (Nat.cast : ℕ → ℝ) (capacity n).2
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)] at w
    norm_num at w
    exact w
  unfold deficit
  rw [Nat.cast_sub (feasible sub)]
  field_simp
  linear_combination (demand S:ℝ) * z

theorem requests (R : Supply d G S) : ∑ j, (R.I j).card = n-1 := by
  have z := sum_fiberwise_of_maps_to (s := range (n-1)) (t := univ) (g := R.o)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at z
  exact z

theorem minimum (P : Cores R T) (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) :
    demand S ≤ (∑ j, (P.C j).edgeFinset.card) + (d+2)*(n-1) := by
  have loc (j : S) : j.val-1 ≤ (P.C j).edgeFinset.card + (R.I j).card*(d+2) := by
    let h := fun i => (leaves (T j) (P.c j i) (P.a j i)).card-1
    have cnt (i) (hi : i ∈ R.I j) :
        (leaves (T j) (P.c j i) (P.a j i)).card = h i + 1 ∧ h i ≤ d := by
      obtain ⟨_,_,_,_,_⟩ := ((P.carve j).bud i hi).size (tr j j.property).2
      unfold h
      omega
    obtain ⟨g,m⟩ := (P.carve j).label (P.f j) (P.inj j)
    exact StarLimit.cutCount (T j) (tr j j.property).1 (P.C j) g R.a h (R.I j)
      (fun i hi => (cnt i hi).2) (fun e => (exactEdges (P.carve j) m (P.atA j)
        (fun i hi => (cnt i hi).1) e).mp)
  have z := sum_le_sum (s := univ) (fun j _ => loc j)
  rw [sum_add_distrib,← sum_mul,requests,mul_comm (n-1)] at z
  unfold demand
  rw [← sum_attach S (fun i => i-1)]
  exact z
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}

def average (C : S → SimpleGraph (Fin n)) := 2*(∑ j, ((C j).edgeFinset.card:ℝ))/n
def slack (S : Finset ℕ) (η : ℝ) (d n : ℕ) :=
  (13*η/2 - η^2)*n - (1 - deficit S n) - 2*(d+2:ℝ)*(n-1)/n

theorem tolerance (P : Cores R T) (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n)
    (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) (x : Fin n)
    (upper : |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n) :
    slack S η d n ≤ average P.C - G.degree x + 8*η*n := by
  have z : (demand S:ℝ) ≤ (∑ j, ((P.C j).edgeFinset.card:ℝ)) + (d+2:ℝ)*(n-1) := by
    have w := Nat.cast_le (α := ℝ) |>.mpr (minimum P tr)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)] at w
    push_cast at w
    exact w
  have y := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg n)
  rw [normalize sub hn,mul_add,add_div,← mul_assoc (2:ℝ) (d+2:ℝ)] at y
  unfold slack average
  linarith [ (abs_le.mp upper).2 ]

theorem five (S : Finset ℕ) (hn : 2 ≤ n) (ep : 0 < η) (eu : η ≤ 1/1000)
    (big : 1+2*(d+2:ℝ) ≤ η*n) : 5*η*n ≤ slack S η d n := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : 2*(d+2:ℝ)*(n-1)/n ≤ 2*(d+2:ℝ) := by
    rw [div_le_iff₀ np]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
  have w : 0 ≤ deficit S n := by unfold deficit; positivity
  have b : η^2 ≤ η/2 := by nlinarith
  unfold slack
  linarith [mul_le_mul_of_nonneg_right b np.le]

def residual (J : SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (rank : S → ℕ) (j : S) :=
  J \ (⨆ i : {i : S // rank i < rank j}, C i.val)

theorem disjointStep (J : SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (rank : S → ℕ) {i j : S} (lt : rank i < rank j) (step : C j ≤ residual J C rank j) :
    Disjoint (C i).edgeSet (C j).edgeSet := by
  refine Set.disjoint_left.mpr fun e a b => ?_
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact (step (show (C j).Adj x y from b)).2
      ((le_iSup (fun t : {t : S // rank t < rank j} => C t.val) ⟨i,lt⟩)
        (show (C i).Adj x y from a))

theorem finish (U : Start d q G S T) (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n)
    (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (ep : 0 < η) (eu : η ≤ 1/1000) (big : 1+2*(d+2:ℝ) ≤ η*n)
    (upper : ∀ x, |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n)
    (Z : ∀ j, Shape U.R T j) (f : ∀ j : S, Fin j → Fin n)
    (ok : ∀ j, (Z j).Fits (f j)) (rank : S → ℕ) (one : Function.Injective rank)
    (pre : ∀ j : S, j.val ∈ front S n (n/q/d) → (Z j).C (f j) = U.F j)
    (step : ∀ j, (Z j).C (f j) ≤ residual (G \ U.R.D) (fun i => (Z i).C (f i)) rank j)
    (gain : ∀ x, average (fun j => (Z j).C (f j)) - 5*η*n ≤
      ∑ j, (((Z j).C (f j)).degree x:ℝ)) :
    Continue U η ∧ Result d η n G S T := by
  obtain ⟨P,e⟩ := assembleCores Z f ok
  have eq := funext e
  rw [← eq] at gain
  have deg := fun k hk => (tr k hk).2
  suffices w : Continue U η from ⟨w,complete U deg w⟩
  have st (j) : P.C j ≤ residual (G \ U.R.D) P.C rank j := by rw [eq];exact step j
  have dis (i j : S) (h : i ≠ j) : Disjoint (P.C i).edgeSet (P.C j).edgeSet := by
    rcases lt_or_gt_of_ne (one.ne h) with lt|lt
    · exact disjointStep _ P.C rank lt (st j)
    exact (disjointStep _ P.C rank lt (st i)).symm
  have old (j : S) (h : j.val ∈ front S n (n/q/d)) : P.C j = U.F j := (e j).trans (pre j h)
  refine ⟨P,old,?_,fun j l h _ _ => dis j l (fun u => h.ne (congrArg Subtype.val u)),?_⟩
  · intro j hj
    refine ⟨fun _ _ a => (st j a).1,fun i hi => ?_⟩
    let l : S := ⟨i,(mem_filter.mp hi).1⟩
    rw [← old l hi]
    exact dis j l (fun u => hj (u.symm ▸ (show l.val ∈ front S n (n/q/d) from hi)))
  intro x
  have bound : average P.C - 5*η*n ≤ ∑ j, ((P.C j).degree x:ℝ) := by
    refine (gain x).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [e j]
  linarith only [debit P deg x, bound, (five S hn ep eu big).trans (tolerance P sub hn tr x (upper x))]
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk

theorem calendarSum (H : ℕ → SimpleGraph (Fin n)) (C : S → SimpleGraph (Fin n))
    (rank : S → ℕ) (one : Function.Injective rank) (limit : ∀ j, rank j < S.card)
    (small : ∀ j, C j ≤ H (rank j)) (next : ∀ j, H (rank j+1) = H (rank j) \ C j)
    (x : Fin n) :
    (∑ j, ((C j).degree x:ℝ)) = val (H 0) x - val (H S.card) x := by
  have eq : univ.image rank = range S.card := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun j _ => mem_range.mpr (limit j)))
    (by simp [card_image_of_injective _ one])
  have diff (j) : ((C j).degree x:ℝ) = val (H (rank j)) x - val (H (rank j+1)) x := by
    rw [next j,StarTrack.remove (small j),sub_sub_cancel]
    rfl
  simp_rw [diff]
  have z := sum_range_sub' (fun i => val (H i) x) S.card
  rw [← eq,sum_image one.injOn] at z
  exact z

def task (U : Start d q G S T) (Z : ∀ j, Shape U.R T j) (rank : S → ℕ)
    (r : ℕ) (C : SimpleGraph (Fin n)) :=
  ∀ j, rank j = r → (∃ f, (Z j).Fits f ∧ (Z j).C f = C) ∧
      (j.val ∈ front S n (n/q/d) → C = U.F j)

def massRef (Z : ∀ j, Shape R T j) := (∑ j : S, StarBridge.vol (T j) (Z j).B)/n

theorem trajectory (U : Start d q G S T) (sub : S ⊆ Icc 2 n) (hn : 2 ≤ n)
    (tr : ∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (ep : 0 < η) (eu : η ≤ 1/1000) (big : 1+2*(d+2:ℝ) ≤ η*n)
    (upper : ∀ x, |(G.degree x:ℝ) - (1-deficit S n+3/2*η)*n| ≤ η^2*n)
    (Z : ∀ j, Shape U.R T j) (rank : S → ℕ) (one : Function.Injective rank)
    (limit : ∀ j, rank j < S.card)
    (a : ℕ → Guide n) (J : SimpleGraph (Fin n)) (subJ : J ≤ G \ U.R.D)
    {c t A : ℝ} (hc : 0 < c) (ht : 0 < t) (budget : Safe (Test n) S.card c t A)
    (start : ∀ i, score (a 0) J i ≤ 0)
    (step : ∀ j < S.card, ∀ H : ℕ → SimpleGraph (Fin n), H 0 = J →
      (∀ i < j, ∃ C, task U Z rank i C ∧ C ≤ H i ∧ H (i+1) = H i \ C) →
      Within (a j) (H j) A → Ready (a j) (a (j+1)) (H j) (task U Z rank j) c)
    (last : ∀ x, (a S.card).hi x + A ≤ val J x - massRef Z + 5*η*n) :
    Continue U η ∧ Result d η n G S T := by
  obtain ⟨H,h0,live,acts⟩ := StarTrack.path a J (task U Z rank) hc ht budget start step
  have ext (j : S) : ∃ f, (Z j).Fits f ∧
      (j.val ∈ front S n (n/q/d) → (Z j).C f = U.F j) ∧
      (Z j).C f ≤ H (rank j) ∧ H (rank j+1) = H (rank j) \ (Z j).C f := by
    obtain ⟨C,w,v,l⟩ := acts _ (limit j)
    obtain ⟨⟨f,h,e⟩,m⟩ := w j rfl
    exact ⟨f,h,by rwa [e],e.symm ▸ v,by rwa [e]⟩
  choose f w m v l using ext
  let C := fun j => (Z j).C (f j)
  have down (i j : ℕ) (ij : i ≤ j) (hj : j ≤ S.card) : H j ≤ H i := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      obtain ⟨C,_,_,e⟩ := acts j hj
      rw [e]
      exact fun _ _ z => ih (by omega) z.1
  refine finish U sub hn tr ep eu big upper Z f w rank one m ?_ ?_
  · intro j x y e
    have h := v j e
    refine ⟨subJ (by rw [← h0];exact down 0 _ (by omega) (limit j).le h),?_⟩
    rw [iSup_adj]
    rintro ⟨⟨i,lt⟩,g⟩
    have u := down (rank i+1) _ lt (limit j).le h
    rw [l i] at u
    exact u.2 g
  intro x
  have eq : massRef Z = average C := by
    rw [massRef,average,mul_sum]
    exact congrArg (· / (n:ℝ)) (sum_congr rfl fun j _ => double _ _ (f j) (w j).1)
  have z := calendarSum H C rank one limit v l x
  rw [h0] at z
  change average C - 5*η*n ≤ ∑ j, ((C j).degree x:ℝ)
  linarith only [eq,z,last x,((live _ le_rfl).1 x).2]
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk

open StarLedger StarSum StarHost StarFive StarLocal
variable (U : Start d q G S T) (Z : ∀ j, Shape U.R T j)
    (rank : S → ℕ) (one : Function.Injective rank) (j : S)
    (a b : Guide n) (J : SimpleGraph (Fin n)) {c : ℝ}

include one in
theorem readyOf (old : j.val ∉ front S n (n/q/d))
    (p : Law (Fin j → Fin n)) (fit : ∀ f, 0 < p.p f → (Z j).Fits f)
    (st : Step a b J (Z j).C p c) :
    Ready a b J (task U Z rank (rank j)) c := by
  refine ⟨_,inferInstance,_,p,st,?_⟩
  intro v hv l eq
  obtain rfl := one eq
  exact ⟨⟨v,fit v hv,rfl⟩,fun h => (old h).elim⟩

include one in
theorem readyPlain (old : j.val ∉ front S n (n/q/d)) (free : U.R.I j = ∅)
    (tree : (T j).IsTree) (deg : (T j).maxDegree ≤ d) (hd : 1 ≤ d) (jp : 0 < j.val)
    {K R : ℕ} {β γ α g u D : ℝ} (kp : 2 ≤ K)
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (high : ∀ x, |frac univ (J.neighborFinset x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J.neighborFinset x ∩ J.neighborFinset y))
    (space : α*n ≤ (n:ℝ)-j.val) (cd : (d:ℝ) ≤ c) (cw : 2*d ≤ c*b.w)
    (lo : ∀ x, StarBridge.vol (T j) (Z j).B/n+d*delta g n ≤ a.lo x-b.lo x)
    (hi : ∀ x, a.hi x-b.hi x ≤ StarBridge.vol (T j) (Z j).B/n-d*delta g n)
    (scale : b.w ≤ a.w*(1-2*(StarLedger.tariff d K β γ α g u D n n j.val / (1-1/(4*(n:ℝ)^2)))))
    (paid : ∀ x, (a.h x-b.h x)*b.w ≥ exterior d K g n n j.val) :
    Ready a b J (task U Z rank (rank j)) c := by
  have eq : (Z j).B = univ := by ext; simp [(Z j).cut.core,free]
  have card : (Z j).B.card = j.val := by simp [eq]
  have lk : Linked (T j) (Z j).B := by rw [eq];exact wholeLink tree
  have pos : (Z j).B.Nonempty := card_pos.mp (by rwa [card])
  obtain ⟨p,ok,mean,rows⟩ := StarLedger.ordinary (n := n) (k := j.val) (d := d) (K := K) (R := R) (G := T j) (B := (Z j).B) (I := Empty) (β := β) (γ := γ) (α := α) (g := g) (u := u) (D := D) tree lk pos deg hd kp (fun x => J.neighborFinset x) univ
    (fun _ : Empty => ∅) reg num many (fun x y => (J.mem_neighborFinset x y).trans (Iff.trans (show J.Adj x y ↔ J.Adj y x from J.adj_comm x y) (J.mem_neighborFinset y x).symm))
    high co (by rw [card_univ,Fintype.card_fin,sub_self]; exact mul_nonneg reg.gap.le (Nat.cast_nonneg _))
    (by rw [card_univ,Fintype.card_fin,card];exact space) (by simp)
  apply readyOf U Z rank one j a b J old p
  · exact fun f hf => ⟨(ok f hf).inj,by simp [free],by simp [masks,free]⟩
  constructor
  · rintro f hf x y ⟨_,i,hi,l,hl,e,rfl,rfl⟩
    exact (J.mem_neighborFinset _ _).mp ((ok f hf).edges i hi l hl e)
  · intro f hf x
    have le : val ((Z j).C f) x ≤ d := Nat.cast_le.mpr
      (physicalDegree (T j) (Z j).B f (ok f hf).inj deg x)
    exact ⟨le.trans cd,(mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans cw⟩
  · intro x
    have w := abs_le.mp (mean x)
    rw [if_pos (mem_univ _),card_univ,Fintype.card_fin] at w
    constructor
    · refine (hi x).trans ?_
      unfold StarTrack.val Shape.C
      linarith only [w.1]
    · refine le_trans ?_ (lo x)
      unfold StarTrack.val Shape.C
      linarith only [w.2]
  · simp only [card_univ,Fintype.card_fin,card] at rows
    exact ⟨_,fun _ => exterior d K g n n j.val,scale,paid,rows⟩

include one in
theorem readyFixed (old : j.val ∈ front S n (n/q/d)) (sub : U.F j ≤ J)
    (cd : ∀ x, val (U.F j) x ≤ c ∧ 2*val (U.F j) x ≤ c*b.w)
    (pay : ∀ x, a.hi x - b.hi x ≤ val (U.F j) x ∧ val (U.F j) x ≤ a.lo x - b.lo x)
    (scale : b.w ≤ a.w) {r : Fin n → ℝ} (fee : ∀ x, (a.h x-b.h x)*b.w ≥ r x)
    (high : ∀ x, val (U.F j) x ≤ r x) :
    Ready a b J (task U Z rank (rank j)) c := by
  refine ⟨Unit,inferInstance,fun _ => U.F j,pureLaw (),?_,?_⟩
  · refine ⟨fun _ _ => sub,fun _ _ => cd,fun x => by rw [mean_const];exact pay x,
      0,r,by simpa using scale,fee,?_⟩
    intro x Y
    rw [mean_const,mul_zero,zero_add]
    exact le_trans (Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq
      (card_neighborFinset_eq_degree _ _))) (high x)
  intro _ _ l eq
  have h := one eq
  subst l
  exact ⟨fixed U j old (Z j),fun _ => rfl⟩
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk

def forbidden (R : Supply d G S) (j : S) := masks R j ∪ (R.I j).image R.a

theorem Light.forbidden (h : Light R) (x) :
    (univ.filter fun j => x ∈ StarBridge.forbidden R j).card ≤ 96*R.L+3 := by
  let A := (univ.filter fun j => x ∈ masks R j)
  let B := ((range (n-1)).filter fun i => R.a i = x).image R.o
  have u : B.card ≤ 1 := card_image_le.trans (h.pin x)
  refine le_trans (card_le_card (t := A ∪ B) ?_) ((card_union_le _ _).trans ?_)
  · intro j e
    rcases mem_union.mp (mem_filter.mp e).2 with t|t
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
    obtain ⟨i,hi,eq⟩ := mem_image.mp t
    obtain ⟨v,w⟩ := mem_filter.mp hi
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨v,eq⟩,w⟩)
  have z : A.card ≤ 96*R.L+2 := h.columns x
  omega

theorem chooseAux (U : Start d q G S T) (qp : 20000 ≤ q) (hn : 6 ≤ n)
    (sub : S ⊆ Icc 2 n) :
    ∃ f : S → Fin n, (∀ j, f j ∉ forbidden U.R j) ∧
      ∀ x, (univ.filter fun j => f j = x).card ≤ 2 := by
  let V := fun j => (univ \ forbidden U.R j) ×ˢ (univ : Finset (Fin 2))
  have cap (j) : S.card ≤ (V j).card := by
    have h := (trims U qp j).2.2
    change 1000*(masks U.R j).card ≤ n at h
    have f : (forbidden U.R j).card ≤ (masks U.R j).card + 2 :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (U.few j)) _)
    have l := card_le_card sub
    simp [V,card_sdiff_of_subset (subset_univ _),Nat.card_Icc] at l ⊢
    omega
  have all (D : Finset S) : ∃ f : S → Fin n × Fin 2, Set.InjOn f ↑D ∧ ∀ j ∈ D, f j ∈ V j := by
    induction D using Finset.induction_on with
    | empty => exact ⟨fun _ => (⟨0,by omega⟩,0),by simp,by simp⟩
    | @insert j D out ih =>
      obtain ⟨f,h,t⟩ := ih
      have lt : D.card < S.card := by
        have a := card_le_univ (insert j D)
        rwa [card_insert_of_notMem out,Fintype.card_coe] at a
      obtain ⟨z,hz,fr⟩ := not_subset.mp (show ¬V j ⊆ D.image f from
        fun e => lt.not_ge ((cap j).trans ((card_le_card e).trans card_image_le)))
      let g := Function.update f j z
      have old (i) (hi : i ∈ D) : g i = f i := Function.update_of_ne (show i ≠ j from fun e => out (e ▸ hi)) _ _
      have fresh (i) (hi : i ∈ D) : g i ≠ g j := by
        rw [old i hi,show g j = z from Function.update_self _ _ _]
        exact fun e => fr (mem_image.mpr ⟨i,hi,e⟩)
      refine ⟨g,?_,?_⟩
      · intro x hx y hy eq
        rcases mem_insert.mp hx with rfl|u <;> rcases mem_insert.mp hy with rfl|v
        · rfl
        · exact (fresh _ v eq.symm).elim
        · exact (fresh _ u eq).elim
        exact h u v (by rwa [old x u,old y v] at eq)
      intro i hi
      rcases mem_insert.mp hi with rfl|u
      · simpa [g] using hz
      rw [old i u]
      exact t _ u
  obtain ⟨f,inj,e⟩ := all univ
  refine ⟨fun j => (f j).1,fun j => (mem_sdiff.mp (mem_product.mp (e _ (mem_univ j))).1).2,?_⟩
  intro x
  let D := univ.filter fun j => (f j).1 = x
  have same : Set.InjOn (fun j => (f j).2) ↑D := by
    intro i hi j hj eq
    exact inj (mem_univ _) (mem_univ _) (Prod.ext
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq)
  change D.card ≤ 2
  rw [← card_image_of_injOn same]
  simpa using card_le_univ (D.image (fun j => (f j).2))
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}

structure Panel (R : Supply d G S) (T : ∀ k, SimpleGraph (Fin k)) (j : S)
    (aux : Fin n) where
  sh : Shape R T j
  A : Finset (Fin j)
  a : Fin j
  v : Fin j
  r : Fin j
  w : Fin j
  z : Fin j
  h : Fin j
  pt : Patch (T j) d sh.B A a v r w z h
  X : Fin n
  Y : Fin n
  hx : X ∉ masks R j
  hy : Y ∉ masks R j
  ne : X ≠ Y
  pins : ∀ f : Fin j → Fin n, f a = X → f w = Y → ∀ i ∈ R.I j, f (sh.a i) = R.a i
  origin : ∀ x, x = X ∨ x = Y → x = aux ∨ x ∈ (R.I j).image R.a

theorem prepare (U : Start d q G S T) (qp : 20000 ≤ q) (j : S)
    (one : (U.R.I j).Nonempty) (tree : (T j).IsTree) (deg : (T j).maxDegree ≤ d)
    (large : (d+1)^7 < j.val) (aux : Fin n) (fr : aux ∉ forbidden U.R j) :
    Nonempty (Panel U.R T j aux) := by
  obtain ⟨a,b,sep,ar,br,_⟩ := both tree deg large
  have cut : Disjoint (StarBud.cut (T j) a.c a.a) (StarBud.cut (T j) b.c b.a) :=
    sep.mono a.sub b.sub
  have left (v) (l : v ∈ a.B) (t : v ∉ StarBud.cut (T j) a.c a.a) :
      v ∈ (univ \ StarBud.cut (T j) a.c a.a) \ StarBud.cut (T j) b.c b.a :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,t⟩,fun h => disjoint_left.mp sep l (b.sub h)⟩
  have right (v) (l : v ∈ b.B) (t : v ∉ StarBud.cut (T j) b.c b.a) :
      v ∈ (univ \ StarBud.cut (T j) a.c a.a) \ StarBud.cut (T j) b.c b.a :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_right.mp sep l (a.sub h)⟩,t⟩
  have p := left _ a.ain a.stay.1
  have r := left _ a.vin a.stay.2
  have s := right _ b.ain b.stay.1
  have t := right _ b.vin b.stay.2
  have first : centerBody a b ⊆ univ \ StarBud.cut (T j) a.c a.a :=
    fun _ h => mem_sdiff.mpr ⟨mem_univ _,fun u => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (a.sub u)⟩
  have extra : aux ∉ masks U.R j := fun h => fr (mem_union_left _ h)
  obtain ⟨inside,diff,_⟩ := trims U qp j
  have ok (i) (hi : i ∈ U.R.I j) : U.R.a i ∉ masks U.R j := (mem_sdiff.mp (inside i hi)).2
  have second := U.few j
  have size := card_pos.mpr one
  rcases (show (U.R.I j).card = 1 ∨ (U.R.I j).card = 2 by omega) with u|u
  · obtain ⟨i,e⟩ := card_eq_one.mp u
    have hi : i ∈ U.R.I j := by simp [e]
    let z : Shape U.R T j := ⟨univ \ StarBud.cut (T j) a.c a.a,fun _ => a.c,fun _ => a.a,
      ⟨fun _ _ => a.bud,fun _ _ => (mem_sdiff.mp p).1,by simp [e],by simp [e]⟩⟩
    have pt := patch tree a b sep ar br (a.bud.remove (wholeLink tree)) first (mem_sdiff.mp p).1
      (mem_sdiff.mp r).1 (mem_sdiff.mp s).1 (mem_sdiff.mp t).1
    refine ⟨⟨z,_,_,_,_,_,_,_,pt,U.R.a i,aux,ok i hi,extra,?_,?_,?_⟩⟩
    · exact fun h => fr (mem_union_right _ (mem_image.mpr ⟨i,hi,h⟩))
    · intro f l _ y hy
      rw [mem_singleton.mp (e ▸ hy : y ∈ ({i} : Finset ℕ))]
      exact l
    rintro x (rfl|rfl)
    · exact Or.inr (mem_image_of_mem _ hi)
    exact Or.inl rfl
  obtain ⟨i,l,il,e⟩ := card_eq_two.mp u
  have hi : i ∈ U.R.I j := by simp [e]
  have hl : l ∈ U.R.I j := by simp [e]
  let c := fun m => if m = i then a.c else b.c
  let o := fun m => if m = i then a.a else b.a
  let D := (univ \ StarBud.cut (T j) a.c a.a) \ StarBud.cut (T j) b.c b.a
  have cr : Carve (T j) D (U.R.I j) c o := by
    rw [e]
    refine ⟨?_,?_,?_,?_⟩
    · simp [c,o,il.symm,a.bud,b.bud]
    · intro m hm
      rcases mem_insert.mp hm with rfl|h
      · simpa only [o,if_pos rfl] using p
      rw [mem_singleton.mp h]
      simpa only [o,if_neg il.symm] using s
    · simp [c,o,il,il.symm,cut,cut.symm]
    simp [c,o,il.symm,D]
  have sub : centerBody a b ⊆ D := fun _ h =>
    mem_sdiff.mpr ⟨first h,fun u => (mem_sdiff.mp h).2 (b.sub u)⟩
  have pt := patch tree a b sep ar br (b.bud.remove (a.bud.remove (wholeLink tree))) sub p r s t
  refine ⟨⟨⟨D,c,o,cr⟩,_,_,_,_,_,_,_,pt,U.R.a i,U.R.a l,ok _ hi,ok _ hl,
    fun h => il (diff hi hl h),?_,?_⟩⟩
  · intro f u v
    change ∀ m ∈ U.R.I j, f (o m) = U.R.a m
    simp [e,o,il.symm,u,v]
  rintro x (rfl|rfl)
  · exact Or.inr (mem_image_of_mem _ hi)
  exact Or.inr (mem_image_of_mem _ hl)
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}

open StarSum StarHost StarLocal
variable {aux : Fin n}

def Panel.W (_ : Panel R T j aux) := univ \ masks R j
def Panel.P (p : Panel R T j aux) := p.W \ {p.X,p.Y}
def Panel.fee (p : Panel R T j aux) (m : ℕ) (g : ℝ) (x : Fin n) :=
  StarTwig.charge d m (p.sh.B \ p.A).card p.X p.Y x p.P.card g n

theorem Panel.small (U : Start d q G S T) (p : Panel U.R T j aux) :
    n ≤ p.P.card + (2*(6*U.R.L+2)+2) := by
  have l : (masks U.R j).card ≤ 2*(6*U.R.L+2) := by
    have e := sum_le_sum (s := U.R.I j) (fun i hi => U.masks i (mem_range.mp (mem_filter.mp hi).1))
    rw [sum_const,smul_eq_mul] at e
    exact card_biUnion_le.trans (e.trans (Nat.mul_le_mul_right _ (U.few j)))
  have w : n ≤ p.W.card + (masks U.R j).card := by
    simpa [Panel.W] using (card_le_card_sdiff_add_card (s := univ) (t := masks U.R j))
  have r : p.W.card ≤ p.P.card + ({p.X,p.Y} : Finset _).card := card_le_card_sdiff_add_card
  have e := card_insert_le p.X ({p.Y} : Finset _)
  rw [card_singleton] at e
  omega

theorem readyOwner (U : Start d q G S T) (Z : ∀ i, Shape U.R T i)
    (rank : S → ℕ) (one : Function.Injective rank) (p : Panel U.R T j aux)
    (same : Z j = p.sh) (old : j.val ∉ front S n (n/q/d))
    (tree : (T j).IsTree) (deg : (T j).maxDegree ≤ d) (hd : 1 ≤ d)
    (a b : Guide n) (J : SimpleGraph (Fin n)) {c : ℝ}
    {K R m : ℕ} {β γ α g u D : ℝ} (kp : 2 ≤ K)
    (reg : Regime β γ α g u D) (num : Numeric d K R β γ α g 3 n)
    (many : 2880 < exponent g α (width d K)^5*n)
    (high : ∀ x, |frac univ (J.neighborFinset x)-D| ≤ u)
    (co : ∀ x y, 3/2*γ+5*g ≤ frac univ (J.neighborFinset x ∩ J.neighborFinset y))
    (exc : (n:ℝ)-p.P.card ≤ g*n) (space : α*n ≤ (p.P.card:ℝ)-p.A.card)
    (mp : 0 < m) (extra : ((p.sh.B \ p.A).card:ℝ)+m ≤ 3/2*γ*(α*n))
    (cd : (d:ℝ) ≤ c) (cw : 2*d ≤ c*b.w)
    (lo : ∀ x, StarTwig.target (T j) p.A p.P x+d*delta g n+p.fee m g x ≤ a.lo x-b.lo x)
    (hi : ∀ x, a.hi x-b.hi x ≤ StarTwig.target (T j) p.A p.P x-d*delta g n)
    (scale : b.w ≤ a.w*(1-2*(StarLedger.tariff d K β γ α g u D n p.P.card p.A.card /
      (1-1/(4*(n:ℝ)^2)))))
    (paid : ∀ x, (a.h x-b.h x)*b.w ≥ exterior d K g n p.P.card p.A.card + p.fee m g x) :
    Ready a b J (task U Z rank (rank j)) c := by
  obtain ⟨l,ok,me,rows⟩ := StarTwig.owner tree p.pt deg hd (fun x => J.neighborFinset x)
    p.W p.P (mem_sdiff.mpr ⟨mem_univ _,p.hx⟩) (mem_sdiff.mpr ⟨mem_univ _,p.hy⟩) p.ne
    sdiff_subset (by simp [Panel.P]) (by simp [Panel.P]) kp reg num many
    (fun x y => by rw [mem_neighborFinset,mem_neighborFinset,J.adj_comm]) high co exc space mp extra
  apply readyOf U Z rank one j a b J old l
  · rw [same]
    intro f hf
    obtain ⟨pg,u,v⟩ := ok f hf
    exact ⟨pg.inj,p.pins f u v,fun i hi => (mem_sdiff.mp (pg.inside i hi)).2⟩
  rw [same]
  refine ⟨?_,?_,?_,_,fun x => exterior d K g n p.P.card p.A.card + p.fee m g x,scale,paid,?_⟩
  · rintro f hf x y ⟨_,i,hi,t,ht,e,rfl,rfl⟩
    exact (J.mem_neighborFinset _ _).mp ((ok f hf).1.edges i hi t ht e)
  · intro f hf x
    have le : val (p.sh.C f) x ≤ d := Nat.cast_le.mpr
      (physicalDegree _ _ _ (ok f hf).1.inj deg x)
    exact ⟨le.trans cd,(mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans cw⟩
  · exact fun x => ⟨(hi x).trans (me x).1,(me x).2.trans (lo x)⟩
  intro x F
  rw [← add_assoc]
  exact rows x F
end
end StarBridge

namespace StarGuide
open StarChoice StarTrack Real Finset SimpleGraph StarHost StarLocal
open scoped Classical
noncomputable section
variable {n d : ℕ} {L c A u γ g : ℝ} {J : SimpleGraph (Fin n)}

def scale (L : ℝ) (n i : ℕ) := exp (-L*i/n)

def profile (L D : ℝ) (e : Fin n → ℝ) (i : ℕ) : Guide n where
  lo x := D - e x
  hi x := D + e x
  h x := n/4 - e x/exp (-L)
  w := scale L n i
  pos := exp_pos _

theorem floorWeight (lp : 0 < L) {i : ℕ} (le : i ≤ n) (np : 0 < n) :
    exp (-L) ≤ scale L n i := by
  apply exp_le_exp.mpr
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr le) (neg_nonpos.mpr lp.le)

theorem discount (i : ℕ) (lp : 0 < L) (large : L ≤ n) {price : ℝ}
    (pr : price ≤ L/(4*n)) :
    scale L n (i+1) ≤ scale L n i * (1-2*price) := by
  have np := lp.trans_le large
  have a : 0 < L/n := div_pos lp np
  have b : L/n ≤ 1 := (div_le_one np).mpr large
  have e : exp (-(L/n)) ≤ 1-L/n/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (L/n))
      (show 0 ≤ 1-L/n/2 by linarith)]
  unfold scale
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_div,neg_div,exp_add]
  refine mul_le_mul_of_nonneg_left (e.trans ?_) (exp_pos _).le
  have t : L/(4*n) = L/n/4 := by ring
  linarith

theorem fee (D E : ℝ) (s t : Fin n → ℝ) {i : ℕ} (le : i+1 ≤ n) (lp : 0 < L)
    (x : Fin n) {r : ℝ} (rp : 0 ≤ r) (h : r ≤ t x - s x) :
    r ≤ ((profile L D s i).h x - (profile L E t (i+1)).h x)*(profile L E t (i+1)).w := by
  simp only [profile,sub_sub_sub_cancel_left,← sub_div]
  have e := floorWeight lp le (by omega)
  calc
    _ ≤ t x - s x := h
    _ = (t x - s x) / exp (-L) * exp (-L) := (div_mul_cancel₀ _ (exp_pos _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left e (div_nonneg (rp.trans h) (exp_pos _).le)

theorem window (D : ℝ) (s : Fin n → ℝ) (i : ℕ) (le : i ≤ n)
    (lp : 0 < L) (np : 0 < n)
    (ok : Within (profile L D s i) J A)
    (narrow : ∀ x, s x + A ≤ u*n)
    (buffer : ∀ x, s x ≤ exp (-L)*n/16) (az : A ≤ (n:ℝ)/8)
    (room : 3/2*γ+5*g ≤ exp (-L)/4) :
    (∀ x, |frac univ (J.neighborFinset x)-D/n| ≤ u) ∧
    ∀ x y, 3/2*γ+5*g ≤ frac univ (J.neighborFinset x ∩ J.neighborFinset y) := by
  have pos : (0:ℝ) < n := by exact_mod_cast np
  have ratio (F : Finset (Fin n)) : frac univ F = (F.card:ℝ)/n := by
    simp [frac]
  constructor
  · intro x
    rw [ratio,card_neighborFinset_eq_degree,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    have t := ok.1 x
    simp only [profile,StarTrack.val] at t
    exact abs_le.mpr ⟨by linarith [narrow x],by linarith [narrow x]⟩
  intro x y
  rw [ratio,le_div_iff₀ pos]
  have low (x) : s x / exp (-L) ≤ (n:ℝ)/16 := by
    rw [div_le_iff₀ (exp_pos _)]
    linarith [buffer x]
  refine (mul_le_mul_of_nonneg_right room pos.le).trans (le_trans ?_ (ok.2 x y).le)
  rw [show exp (-L)/4*n = (n:ℝ)/4*exp (-L) by ring]
  apply mul_le_mul _ (floorWeight lp le np) (exp_pos _).le
  · simp only [profile]
    linarith [low x,low y]
  simp only [profile]
  linarith [low x,low y]

theorem priceRange (lp : 0 < L) {i : ℕ} (le : i ≤ n) (np : 0 < n)
    (cd : 2*d/exp (-L) ≤ c) :
    (d:ℝ) ≤ c ∧ 2*d ≤ c*scale L n i := by
  have f := (div_le_iff₀ (exp_pos _)).mp cd
  have u : 0 ≤ c := le_trans (by positivity) cd
  have z := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr lp.le)) u
  exact ⟨by linarith, f.trans (mul_le_mul_of_nonneg_left (floorWeight lp le np) u)⟩
end
end StarGuide

namespace StarGuide
open StarChoice StarTrack Real Finset SimpleGraph StarHost StarLocal
open scoped Classical
noncomputable section
variable {n d : ℕ} {L c A u γ g : ℝ} {J : SimpleGraph (Fin n)}

open StarSum StarFair StarDebit
variable {K : ℕ} {β α D η M m N : ℝ}

def speed (η : ℝ) := 160 * exp 1 / η

theorem penalty (reg : Regime β γ α g u D) (up : 0 ≤ u) (cover : γ ≤ D) :
    0 ≤ errRate (u+5*g) β γ D ∧ errRate (u+5*g) β γ D ≤ 1 := by
  have gp := reg.gp
  have bp := reg.bp
  have dp := gp.trans_le cover
  have gap := reg.gap
  have f := (div_le_iff₀ bp).mp (show 2*(u+5*g)/β ≤ γ/8 by linarith [reg.flat])
  unfold errRate
  refine ⟨by positivity,?_⟩
  have e : 8*(u+5*g)/(β*γ) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];linarith
  have t : (u+5*g)/(D*β) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right cover bp.le]
  linarith

theorem price (reg : Regime β γ α g u D) (up : 0 ≤ u) (cover : γ ≤ D)
    (ep : 0 < η) (eu : η ≤ 1) (de : η ≤ D)
    (np : 1 ≤ N) (ml : N/2 ≤ M) (mu : M ≤ N) (mp : 0 ≤ m) (mn : m ≤ N)
    (risk : StarFair.scale β ≤ (M-1)/2) (ch : width d K ≤ α*N)
    (tiny : g ≤ 1/32) (cost : 6*d*StarFair.scale β*g ≤ 1) :
    StarLedger.tariff d K β γ α g u D N M m / (1-1/(4*N^2)) ≤ speed η/(4*N) := by
  have bp := reg.bp
  have gap := reg.gap
  have dp := ep.trans_le de
  have ap := reg.ap
  have sp : 0 < StarFair.scale β := by unfold StarFair.scale;positivity
  have big : 0 < M-1 := by linarith
  have pp : 0 < M := by linarith
  have nn : 0 < N := by linarith
  have q : StarFair.scale β/(M-1) ≤ 1/2 := by rw [div_le_iff₀ big];linarith
  have r : (StarFair.scale β/(M-1))^2 ≤ 1/4 := by
    nlinarith [div_pos sp big]
  have sz : width d K/(α*N) ≤ 1 := (div_le_one (by positivity)).mpr ch
  have ex : (StarFair.scale β/(M-1))^2 + 4*(1+width d K/(α*N))*(3*g) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right sz gap.le]
  have s : 2*d*StarFair.scale β*M*(3*g) ≤ N := by
    linarith [mul_le_mul_of_nonneg_right cost pp.le]
  obtain ⟨rp,ru⟩ := penalty reg up cover
  have t : 2*m*errRate (u+5*g) β γ D ≤ 2*N := by
    linarith [mul_le_mul_of_nonneg_left ru mp]
  have z : 2*m/D ≤ 2*N/η := div_le_div₀ (by positivity) (by linarith) ep de
  have a : N ≤ N/η := by rw [le_div_iff₀ ep]; nlinarith
  have b : 2*m/D+(2*d*StarFair.scale β*M*(3*g)+2*m*errRate (u+5*g) β γ D) ≤ 5*N/η := by
    rw [mul_div_assoc 2 N] at z
    rw [mul_div_assoc 5 N]
    linarith only [a,z,s,t]
  have v : (1:ℝ)/2 ≤ 1-1/(4*N^2) := by
    have t : 1/(4*N^2) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];nlinarith
    linarith
  unfold StarLedger.tariff
  have e : exp 1 * (5*N/η) / (N/2)^2 / (1/2) = speed η / (4*N) := by
    unfold speed
    field_simp
    ring
  rw [← e]
  exact div_le_div₀ (by positivity) (div_le_div₀ (by positivity) (mul_le_mul
    (exp_le_exp.mpr ex) b (by positivity) (exp_pos _).le)
    (by positivity) (pow_le_pow_left₀ (by positivity) ml _)) (by norm_num) v

theorem simultaneous (n r : ℕ) (np : 0 < n) (le : r ≤ n) (cp : 0 < c) (ap : 0 < A)
    (tail : (2*(n:ℝ)+n^2)*exp (-(A^2)/(2*n*c^2)) < 1) :
    Safe (Test n) r c (A/(n*c^2)) A := by
  have h : Safe (Test n) n c (A/(n*c^2)) A := by
    apply StarChoice.azuma cp ap np
    simpa [Test,Fintype.card_sum,Fintype.card_prod,two_mul,pow_two] using tail
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity))) (Nat.cast_nonneg _)) h
end
end StarGuide

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}

def block (R : Supply d G S) (aux : S → Fin n) (j : S) :=
  insert (aux j) (forbidden R j)
def active (R : Supply d G S) (aux : S → Fin n) (j : S) :=
  insert (aux j) ((R.I j).image R.a)

theorem aggregate (U : Start d q G S T) (light : Light U.R) (qp : 20000 ≤ q)
    (hn : 6 ≤ n) (sub : S ⊆ Icc 2 n) :
    ∃ aux : S → Fin n, (∀ j, aux j ∉ forbidden U.R j) ∧
      (∀ x, (univ.filter fun j => x ∈ block U.R aux j).card ≤ 96*U.R.L+5) ∧
      ∀ x, (univ.filter fun j => x ∈ active U.R aux j).card ≤ 3 := by
  obtain ⟨f,ok,u⟩ := chooseAux U qp hn sub
  have cnt (A : S → Finset (Fin n)) (x) :
      (univ.filter fun j => x ∈ insert (f j) (A j)).card ≤
        2 + (univ.filter fun j => x ∈ A j).card := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add (u x) le_rfl))
    intro j hj
    simp only [mem_filter,mem_insert,mem_univ,true_and,mem_union] at hj ⊢
    exact hj.imp Eq.symm id
  refine ⟨f,ok,fun x => (cnt (forbidden U.R) x).trans (by have := light.forbidden x;omega),?_⟩
  intro x
  refine (cnt (fun j => (U.R.I j).image U.R.a) x).trans (Nat.add_le_add_left (show _ ≤ 1 from ?_) 2)
  refine le_trans (card_le_card ?_) ((card_image_le (f := U.R.o)).trans (light.pin x))
  intro j hj
  obtain ⟨i,hi,e⟩ := mem_image.mp (mem_filter.mp hj).2
  obtain ⟨a,b⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨a,e⟩,b⟩

theorem Panel.included {aux : S → Fin n} (p : Panel R T j (aux j)) (x) :
    (x ∉ p.P → x ∈ block R aux j) ∧ (x = p.X ∨ x = p.Y → x ∈ active R aux j) := by
  have hit (h : x = p.X ∨ x = p.Y) : x ∈ active R aux j := mem_insert.mpr (p.origin x h)
  refine ⟨?_,hit⟩
  intro h
  by_cases m : x ∈ masks R j
  · exact mem_insert_of_mem (mem_union_left _ m)
  have o : x = p.X ∨ x = p.Y := by
    by_contra ne
    exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,m⟩,by simpa using ne⟩)
  exact mem_insert.mpr ((p.origin x o).imp_right (fun t => mem_union_right _ t))

theorem budget (S : Finset ℕ) (n : ℕ) (b d e : ℝ) (dp : 0 ≤ d)
    (A B : S → Prop) (f : S → ℝ) (x y : ℕ)
    (aa : (univ.filter A).card ≤ x) (bb : (univ.filter B).card ≤ y)
    (day : ∀ j, f j ≤ b + (if A j then d else 0) + (if B j then d else 0))
    (bp : 0 ≤ b) (sz : S.card ≤ n) (cap : n*b+((x:ℝ)+y)*d ≤ e) : ∑ j, f j ≤ e := by
  refine (sum_le_sum (s := univ) (fun j _ => day j)).trans (le_trans ?_ cap)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
    card_univ,Fintype.card_coe,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,add_mul,add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) bp) (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr aa) dp) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bb) dp))
end
end StarBridge

namespace StarBridge
open StarLink StarBud SimpleGraph StarEarly Finset
open scoped Classical
noncomputable section
variable {n d q k : ℕ} {η : ℝ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}
    {T : ∀ k, SimpleGraph (Fin k)} {R : Supply d G S}
open StarTrack StarChoice StarWalk
open StarTwig StarLedger
variable {j : S}

def incidence (F : SimpleGraph (Fin k)) (A B : Finset (Fin k)) := ∑ i ∈ A, wt F B i

theorem turn (F : SimpleGraph (Fin k)) (A B : Finset (Fin k)) :
    incidence F A B = incidence F B A := by
  have id (X Y : Finset (Fin k)) : incidence F X Y =
      ∑ i ∈ X, ∑ j ∈ Y, if F.Adj i j then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,wt]
    congr 2
    ext
    simp
  rw [id,id,sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [F.adj_comm i j]

theorem volumeLoss (F : SimpleGraph (Fin k)) {A B : Finset (Fin k)}
    (sub : A ⊆ B) (deg : F.maxDegree ≤ d) :
    StarBridge.vol F A ≤ StarBridge.vol F B ∧
    StarBridge.vol F B ≤ StarBridge.vol F A + 2*(d:ℝ)*(B \ A).card := by
  have e (S) : incidence F B S = incidence F (B \ A) S + incidence F A S :=
    (sum_sdiff sub).symm
  have cap (S) : 0 ≤ incidence F (B \ A) S ∧ incidence F (B \ A) S ≤ (B \ A).card*(d:ℝ) := by
    refine ⟨sum_nonneg fun i _ => (wtBound F S deg i).1,?_⟩
    simpa [incidence] using (sum_le_sum (s := B \ A) fun i _ => (wtBound F S deg i).2)
  change incidence F A A ≤ incidence F B B ∧ incidence F B B ≤ incidence F A A + _
  rw [e B,turn F A B,e A]
  constructor <;> linarith only [(cap A).1,(cap A).2,(cap B).1,(cap B).2]

theorem bias (F : SimpleGraph (Fin k)) {A B : Finset (Fin k)}
    (sub : A ⊆ B) (deg : F.maxDegree ≤ d) (P : Finset (Fin n))
    (room : A.card < P.card) (x : Fin n) :
    |StarTwig.target F A P x - StarBridge.vol F B/n| ≤
      ((d:ℝ)*((n:ℝ)-P.card)+2*(d:ℝ)*(B \ A).card)/n + (if x ∈ P then 0 else (d:ℝ)) := by
  have le : P.card ≤ n := by simpa using card_le_univ P
  have mp : (0:ℝ) < P.card := by exact_mod_cast Nat.zero_lt_of_lt room
  have mn : (P.card:ℝ) ≤ n := Nat.cast_le.mpr le
  have np := mp.trans_le mn
  have h := volumeLoss F sub deg
  have u := loadBounds F A deg
  have e : StarBridge.vol F A ≤ P.card*(d:ℝ) :=
    u.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr room.le) (Nat.cast_nonneg _))
  have t : 0 ≤ (d:ℝ)*((n:ℝ)-P.card) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr mn)
  unfold StarTwig.target
  split
  · rw [add_zero,abs_le]
    have l := div_le_div_of_nonneg_left u.1 mp mn
    have r : StarBridge.vol F A/P.card - StarBridge.vol F A/n ≤ (d:ℝ)*(n-P.card)/n := by
      rw [div_sub_div _ _ mp.ne' np.ne',div_le_div_iff₀ (by positivity) np]
      have w := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr mn)
      linarith only [mul_le_mul_of_nonneg_right w np.le]
    have p : StarBridge.vol F B/n ≤ StarBridge.vol F A/n + 2*(d:ℝ)*(B \ A).card/n := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right h.2 np.le
    rw [add_div]
    constructor <;> linarith only [l,r,p,div_le_div_of_nonneg_right h.1 np.le,div_nonneg t np.le,
      show 0 ≤ 2*(d:ℝ)*(B \ A).card/n by positivity]
  rw [zero_sub,abs_neg,abs_of_nonneg (div_nonneg (u.1.trans h.1) np.le),div_le_iff₀ np,add_mul,
    div_mul_cancel₀ _ np.ne']
  linarith only [e,h.2,t]
end
end StarBridge
