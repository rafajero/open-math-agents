import Saturate

/-!
# Rigidity of the two-list inequality on a charged edge

LKS-19, @rafajero with Codex. See Root.md §4, Next.md §§8–9 and
Charged.lean. The cut reversal comes from the permutation method of
GPT-6 Astra in the FrontierMath Erdős benchmark. See ES-NOTICE.md
and ES-LICENSE for attribution of Erdos548.lean.
-/

open SimpleGraph Erdos548 Finset
namespace LKS.EqualEdge
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable
variable {U V : Type} [DecidableEq V] [Fintype V]

/-- Complete a prescribed prefix to a permutation of the host. -/
lemma finish (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (p : List V) (hp : p.Nodup) : ∃ q, (p ++ q).Perm l := by
  classical
  let B := p.toFinsetᶜ
  have nd : (p ++ B.toList).Nodup := by
    refine List.nodup_append.mpr ⟨hp,nodup_toList _,?_⟩
    rintro a ha b hb rfl
    exact mem_compl.mp (mem_toList.mp hb) (List.mem_toFinset.mpr ha)
  refine ⟨B.toList,(List.perm_ext_iff_of_nodup nd hl).mpr ?_⟩
  intro v
  by_cases h : v ∈ p <;> simp [B,h,hall v]

variable [Fintype U]

/-- Tightness upgrades the reversal injection of Charged.edgeMove to a
bijection. Thus every good mark at r reverses to a good mark at s. -/
lemma reverseGood (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (flip : c r = !c s)
    (G : SimpleGraph V) (L : Bool → Finset V) (low : Finset V) (t : U → ℕ)
    (zero : t r = 0) (supp : c s = true → t s = 0)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (eq : Charged.count T r c G L low t l +
      t s * ((L false ∩ low).card * (l.length-1).factorial) ≤
      fullWordCount l (Lists.mark G L (c r)) (fun _ _ => True))
    (p : List V × ℕ)
    (hp : p ∈ fullGoodWordCuts l (Lists.mark G L (c r)) (Charged.family T r c G L low t)) :
    reverseCutPair p ∈ fullGoodWordCuts l (Lists.mark G L (c s)) (Charged.family T s c G L low t) := by
  classical
  have same (i) (h : i ≠ s) : 0 = t i := by
    have all : (univ : Finset U) = {r,s} := by
      symm
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ,ht,card_pair e.ne]
    have hi := mem_univ i
    rw [all,mem_insert,mem_singleton] at hi
    rw [hi.resolve_right h,zero]
  have other : c s = !c r := by rw [flip,Bool.not_not]
  have base := Charged.edge T s r e.symm ht c other G L low (fun _ => 0) rfl
    (fun _ => rfl) l hl hall
  rw [Nat.zero_mul,Nat.add_zero] at base
  have pay := Charged.charge T s c G L low (fun _ => 0) t same rfl supp l hl hall
  rw [flip,Lists.reverseBase L (c s) G l hl hall] at eq
  have le : Charged.count T r c G L low t l ≤ Charged.count T s c G L low t l := by omega
  let A := fullGoodWordCuts l (Lists.mark G L (c s)) (Charged.family T s c G L low t)
  let B := fullGoodWordCuts l (Lists.mark G L (c r)) (Charged.family T r c G L low t)
  have onto : Set.SurjOn reverseCutPair (A : Set (List V × ℕ)) B := by
    refine Finset.surjOn_of_injOn_of_card_le reverseCutPair ?_ ?_ le
    · exact fun q h => Charged.edgeMove T r s e ht c flip G L low t zero supp l q h
    exact fun _ _ _ _ h => reverseCutPair_injective h
  obtain ⟨q,hq,rfl⟩ := onto hp
  rw [reverseCutPair_involutive q]
  exact hq

/-- At equality, if a prefix x,p,y supports some placement at x and y is a
low marked endpoint, then x together with p must supply at least t(s)+1
distinct high neighbors of y. The placement need not have used y. -/
lemma direct (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (cr : c r = true) (cs : c s = false)
    (G : SimpleGraph V) (H : Finset V) (t : U → ℕ) (zero : t r = 0)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (eq : Charged.count T r c G (fun b => if b then H else univ) Hᶜ t l +
      t s * (Hᶜ.card * (l.length-1).factorial) ≤
      fullWordCount l (Lists.mark G (fun b => if b then H else univ) true) (fun _ _ => True))
    (x y : V) (hx : x ∈ H) (hy : y ∈ Hᶜ) (xy : G.Adj x y)
    (p : List V) (nd : (x::(p++[y])).Nodup)
    (ok : Charged.family T r c G (fun b => if b then H else univ) Hᶜ t x (p++[y]).toFinset)
    (B : Finset V) (cap : ∀ v, v = x ∨ v ∈ p → v ∈ H → G.Adj y v → v ∈ B) :
    t s + 1 ≤ B.card := by
  classical
  let L : Bool → Finset V := fun b => if b then H else univ
  obtain ⟨q,perm⟩ := finish l hl hall _ nd
  let k := p.length + 1
  let a := (p++[y])++q
  have hk : k = (p++[y]).length := by simp [k]
  have take : a.take k = p++[y] := by rw [hk]; exact List.take_left
  have hq : (x::a).Perm l := perm
  have lt : k < l.length := by
    rw [← hq.length_eq,List.length_cons,hk]
    simp only [a,List.length_append]
    omega
  have m : Lists.mark G L (c r) x y := by simp [Lists.mark,cr,L,hx,xy]
  have good : (x::a,k) ∈ fullGoodWordCuts l (Lists.mark G L (c r))
      (Charged.family T r c G L Hᶜ t) := by
    apply (mem_fullGoodWordCuts _ _ _ _ _).mpr
    refine ⟨hq,lt,x,a,rfl,?_⟩
    rw [take]
    exact ⟨⟨y,List.getLast?_concat,m⟩,ok⟩
  have tight : Charged.count T r c G L Hᶜ t l +
      t s * ((L false ∩ Hᶜ).card * (l.length-1).factorial) ≤
      fullWordCount l (Lists.mark G L (c r)) (fun _ _ => True) := by
    simpa only [L,cr,Bool.false_eq_true,if_false,univ_inter] using eq
  have back := reverseGood T r s e ht c (by simp [cr,cs]) G L Hᶜ t zero
    (by simp [cs]) l hl hall tight _ good
  have step := ((mem_fullGoodWordCuts _ _ _ _ _).mp back).2.2
  obtain ⟨u,rev,take'⟩ := Charged.reversal x y a p k
    (by rw [hk]; simp [a]) take
  change FullWordQualifies _ _ (reverseWordAt (x::a) (k+1)) k at step
  rw [rev,fullWordQualifies_cons,take'] at step
  obtain ⟨f,fs,fc,span,W,sz,edge,_,ws⟩ := step.2
  have sub : insert (f r) (W s) ⊆ B := by
    intro v hv
    rcases mem_insert.mp hv with h|h
    · subst v
      apply cap
      · have mem := (mem_insert.mp (span r)).resolve_left
          (fun h => e.ne (f.injective (h.trans fs.symm)))
        simpa [or_comm] using mem
      · simpa [cr,L] using fc r
      rw [← fs]; exact f.toHom.map_adj e.symm
    apply cap
    · simpa [or_comm] using ws _ h
    · exact (edge _ _ h).1
    rw [← fs]; exact (edge _ _ h).2.1
  have le := card_le_card sub
  have free : f r ∉ W s := fun h => (edge _ _ h).2.2 r rfl
  rw [card_insert_of_notMem free,sz,fs,if_pos hy] at le
  exact le

/-- The three-letter prefix x,w,y forces unit demand whenever a low
neighbor y and a high neighbor w share the high head x. -/
lemma one (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (cr : c r = true) (cs : c s = false)
    (G : SimpleGraph V) (H : Finset V) (t : U → ℕ)
    (zero : t r = 0) (pos : 0 < t s)
    (l : List V) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (eq : Charged.count T r c G (fun b => if b then H else univ) Hᶜ t l +
      t s * (Hᶜ.card * (l.length-1).factorial) ≤
      fullWordCount l (Lists.mark G (fun b => if b then H else univ) true) (fun _ _ => True))
    (x : V) (hx : x ∈ H) (w : V) (hw : w ∈ H) (xw : G.Adj x w)
    (y : V) (hy : y ∈ Hᶜ) (xy : G.Adj x y) : t s = 1 := by
  classical
  have wy : w ≠ y := fun h => mem_compl.mp hy (h ▸ hw)
  have bound : t s + 1 ≤ ({x,w} : Finset V).card := by
    apply direct T r s e ht c cr cs G H t zero l hl hall eq x y hx hy xy [w]
    · simp [xw.ne,xy.ne,wy]
    · refine Charged.edgePlacement T r s e ht c (by simp [cr,cs]) G _ Hᶜ t zero x w _ ∅
        ?_ (by simp) (by simp [hw]) (by simp)
      simp [Lists.mark,cs,hx,xw.symm]
    intro v hv _ _
    simpa using hv
  rw [card_pair xw.ne] at bound
  omega

/-- At equality the low neighbors of any high head with a high neighbor
have identical neighborhoods in H. The four-letter test uses x,v,y,z. -/
theorem twins {n : ℕ} (T : SimpleGraph U) (r s : U) (e : T.Adj r s)
    (ht : Fintype.card U = 2) (c : U → Bool) (cr : c r = true) (cs : c s = false)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : Finset (Fin n)) (t : U → ℕ)
    (zero : t r = 0) (pos : 0 < t s)
    (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ b, b ∈ l)
    (eq : Charged.count T r c G (fun b => if b then H else univ) Hᶜ t l +
      t s * (Hᶜ.card * (l.length-1).factorial) ≤
      fullWordCount l (Lists.mark G (fun b => if b then H else univ) true) (fun _ _ => True))
    (x : Fin n) (hx : x ∈ H) (w : Fin n) (hw : w ∈ H) (xw : G.Adj x w) :
    ∀ y ∈ Hᶜ, G.Adj x y → ∀ z ∈ Hᶜ, G.Adj x z → ∀ v ∈ H, G.Adj y v → G.Adj z v := by
  classical
  intro y hy xy z hz xz v hv yv
  have unit := one T r s e ht c cr cs G H t zero pos l hl hall eq x hx w hw xw y hy xy
  by_contra no
  have xv : x ≠ v := fun h => no (h ▸ xz.symm)
  have vz : v ≠ z := fun h => mem_compl.mp hz (h ▸ hv)
  have yz : y ≠ z := fun h => no (h ▸ yv)
  have bound : t s + 1 ≤ ({x} : Finset (Fin n)).card := by
    apply direct T r s e ht c cr cs G H t zero l hl hall eq x z hx hz xz [v,y]
    · simp [xv,xy.ne,xz.ne,yv.ne.symm,vz,yz]
    · refine Charged.edgePlacement T r s e ht c (by simp [cr,cs]) G _ Hᶜ t zero x y _ {v}
        ?_ (by simp) (by rw [if_pos hy,unit,card_singleton]) ?_
      · simp [Lists.mark,cs,hx,xy.symm]
      intro a ha
      rw [mem_singleton.mp ha]
      exact ⟨hv,yv,xv.symm,by simp⟩
    intro a ha high adj
    rcases ha with rfl|h
    · exact mem_singleton_self _
    rw [List.mem_cons,List.mem_singleton] at h
    rcases h with rfl|rfl
    · exact (no adj).elim
    exact (mem_compl.mp hy high).elim
  rw [card_singleton] at bound
  omega

end LKS.EqualEdge
