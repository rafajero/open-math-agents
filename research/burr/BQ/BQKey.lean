import Branch
namespace BurrP1.Batch.LocalMove.Replant
open SimpleGraph Finset
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} {k m : ℕ}
variable (D : Digraph V) (A : Set V) (p q w s : V)
set_option maxHeartbeats 800000

def Complete := ∀ x ∈ A, ∀ y ∈ A, x≠y → D.Adj x y ∨ D.Adj y x
def side (A : Set V) (p q w : V) := {x ∈ A | x≠p ∧ x≠q ∧ x≠w}
def eligible := {x ∈ side A p q w | Ready D A true 1 x}

structure Start : Prop where
  old : [p,q,w,s].Nodup
  ip : p ∈ A
  iq : q ∈ A
  iw : w ∈ A
  is : s ∈ A
  rp : Ready D A true 1 p
  rq : Ready D A true 1 q
  rw : Ready D A true 1 w
  rs : Ready D A true 1 s
  pq : D.Adj p q
  pw : D.Adj p w
  wq : D.Adj w q
  ws : D.Adj w s

def Fixed := ∃ b c d z, Fits D A p b c d z

def Key :=
  (∃ x ∈ side A p q w, D.Adj p x) ∨
  (∃ x ∈ Winners D (eligible D A p q w), D.Adj x q ∨ D.Adj x w)

theorem ready [Fintype V] {x y z : V} (hy : y∈A) (hz : z∈A) (ne : y≠z)
    (e : D.Adj x y) (f : D.Adj x z) : Ready D A true 1 x := by
  unfold Ready
  exact (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨y,⟨hy,e⟩,z,⟨hz,f⟩,ne⟩

theorem necessity (fix : Fixed D A p) : Key D A p q w := by
  obtain ⟨b,c,d,z,old,_,ba,ca,da,za,pz,pb,cb,cd,_,_,rc,rd⟩ := fix
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil, or_false,not_or] at old
  by_cases third : ∃ x ∈ side A p q w, D.Adj p x
  · exact .inl third
  have either (x) (xa : x∈A) (xp : p≠x) (e : D.Adj p x) : x=q ∨ x=w := by
    by_contra! no
    exact third ⟨x,⟨xa,xp.symm,no⟩,e⟩
  have eb := either b ba old.1.1 pb
  have ez := either z za old.1.2.2.2 pz
  have hc : c ∈ eligible D A p q w := ⟨⟨ca,by grind⟩,rc⟩
  have hd : d ∈ eligible D A p q w := ⟨⟨da,by grind⟩,rd⟩
  exact .inr ⟨c,⟨hc,d,hd,by grind,cd⟩,by rcases eb with rfl|rfl <;> tauto⟩

theorem witness (st : Start D A p q w s) {x : V}
    (hx : x ∈ Winners D (eligible D A p q w)) (a : D.Adj x q ∨ D.Adj x w) :
    Fixed D A p := by
  obtain ⟨⟨⟨xa,xp,xq,xw⟩,rx⟩,y,⟨⟨ya,yp,yq,yw⟩,ry⟩,ne,e⟩ := hx
  have old := st.old
  rcases a with u|u
  · refine ⟨q,x,y,w,?_,st.ip,st.iq,xa,ya,st.iw,st.pw,st.pq,u,e,st.rp,st.rq,rx,ry⟩
    simp at old ⊢;grind
  refine ⟨w,x,y,q,?_,st.ip,st.iw,xa,ya,st.iq,st.pq,st.pw,u,e,st.rp,st.rw,rx,ry⟩
  simp at old ⊢;grind

theorem third [Fintype V] (st : Start D A p q w s) (tour : Complete D A)
    (many : 4≤(side A p q w).ncard)
    (ext : ∃ x ∈ side A p q w,D.Adj p x) : Fixed D A p := by
  have old := st.old
  obtain ⟨x,⟨xa,xp,xq,xw⟩,px⟩ := ext
  by_cases additional : ∃ x ∈ side A p q w, x≠s ∧ D.Adj p x
  · obtain ⟨t,⟨ta,tp,tq,tw⟩,ts,pt⟩ := additional
    refine ⟨q,w,s,t,?_,st.ip,st.iq,st.iw,st.is,ta,pt,st.pq,st.wq,st.ws,
      st.rp,st.rq,st.rw,st.rs⟩
    simp at old ⊢;grind
  have xs : x=s := by by_contra no;exact additional ⟨x,⟨xa,xp,xq,xw⟩,no,px⟩
  subst x
  let F := side A p q w \ {s}
  let G := Winners D F
  have outer (i) (h : i ∈ F) : D.Adj i p :=
    (tour i h.1.1 p st.ip h.1.2.1).resolve_right (fun e => additional ⟨i,h.1,h.2,e⟩)
  have keep (i) (h : i ∈ G) : i ∈ eligible D A p q w := by
    obtain ⟨hi,j,hj,_,a⟩ := h
    exact ⟨hi.1,ready D A hj.1.1 st.ip hj.1.2.1 a (outer i hi)⟩
  have ct := Set.ncard_le_ncard (show side A p q w ⊆ F ∪ {s} from
    fun i hi => or_iff_not_imp_right.mpr (fun h => ⟨hi,h⟩))
  have low := ct.trans (Set.ncard_union_le _ _)
  rw [Set.ncard_singleton] at low
  have l := loseOne D F (fun i hi j hj => tour i hi.1.1 j hj.1.1)
  change F.ncard ≤ G.ncard+1 at l
  have l' := loseOne D G (fun i hi j hj => tour i hi.1.1.1 j hj.1.1.1)
  obtain ⟨u,hu,v,hv,uv,e⟩ := (Set.ncard_pos (s:=Winners D G) (Set.toFinite _)).mp (by omega)
  obtain ⟨⟨ua,up,uq,uw⟩,us⟩ := hu.1
  have ne : u≠s := us
  rcases tour u ua w st.iw uw with h|h
  · exact witness D A p q w s st ⟨keep _ hu,v,keep _ hv,uv,e⟩ (.inr h)
  refine ⟨q,w,u,s,?_,st.ip,st.iq,st.iw,ua,st.is,px,st.pq,st.wq,h,st.rp,st.rq,st.rw,(keep _ hu).2⟩
  simp at old ⊢;grind

theorem fixedIff [Fintype V] (st : Start D A p q w s) (tour : Complete D A)
    (many : 4≤(side A p q w).ncard) : Fixed D A p ↔ Key D A p q w := by
  refine ⟨necessity D A p q w,?_⟩
  rintro (ex|⟨x,hx,a⟩)
  · exact third D A p q w s st tour many ex
  exact witness D A p q w s st hx a

#print axioms ready
#print axioms necessity
#print axioms witness
#print axioms third
#print axioms fixedIff
end BurrP1.Batch.LocalMove.Replant
