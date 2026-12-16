import CPBundle
/- Burr L13.5 CQ. Rafael Jerônimo de Lima e Silva (@rafajero) with Codex.
   Two donor spines for a common receiver, in the reversed orientation.
   Collision losses are charged before testing the cross-arcs. -/
namespace BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third
open Finset SimpleGraph Thirteen
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
variable {V : Type} [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (ori : ∀ x y,A x y → ¬A y x) {t c n m k l s d b : ℕ}
set_option maxHeartbeats 3000000

/- A threshold split, with no injectivity requirement on the list sizes.
   Install the labels above the strict cut first, then fill ties. -/
theorem quota (f : Fin t → ℕ) :
    ∃ I : Finset (Fin t), (∀ i∈I, I.card≤f i) ∧ ∀ i∉I, f i≤I.card := by
  let L := fun j => univ.filter fun i => j≤f i
  let D := (range (t+1)).filter fun j => j≤(L j).card
  have dz : 0∈D := by simp [D]
  obtain ⟨r,hr,mx⟩ := D.exists_max_image id ⟨_,dz⟩
  have top : (L (r+1)).card ≤ r := by
    by_contra! large
    have high : (L (r+1)).card ≤ t := by simpa using card_le_univ (L (r+1))
    have a : r+1∈D := mem_filter.mpr ⟨mem_range.mpr (by omega),large⟩
    exact (Nat.lt_succ_self r).not_ge (mx _ a)
  have sub : L (r+1) ⊆ L r := fun _ h => mem_filter.mpr
    ⟨mem_univ _,le_trans (Nat.le_succ _) (mem_filter.mp h).2⟩
  obtain ⟨I,inc,lim,eq⟩ := exists_subsuperset_card_eq sub top (mem_filter.mp hr).2
  refine ⟨I,fun i hi => eq.symm ▸ (mem_filter.mp (lim hi)).2,?_⟩
  intro i hi
  rw [eq];by_contra! bigger
  exact hi (inc (mem_filter.mpr ⟨mem_univ _,bigger⟩))

theorem split (f : Fin t → ℕ) :
    ∃ I : Finset (Fin t), (∀ i∈I, 2*I.card≤f i+1) ∧ ∀ i∉I, f i≤2*I.card := by
  obtain ⟨I,hi,lo⟩ := quota (fun z => (f z+1)/2)
  exact ⟨I,fun i h => by have a : I.card≤(f i+1)/2 := hi i h; omega,
    fun i h => by have a : (f i+1)/2≤I.card := lo i h;omega⟩

omit [DecidableEq V] in
theorem combine (W U R : Finset V) (x : Fin t → V) (f : Fin t → ℕ)
    (I J : Finset (Fin t)) (left : Can A U x f I) (right : Can A R x f J)
    (u : U ⊆ W) (v : R ⊆ W) (clear : Disjoint U R)
    (cover : I ∪ J=univ) : Can A W x f univ := by
  obtain ⟨P,hp,dp⟩ := left
  obtain ⟨Q,hq,dq⟩ := right
  have nt (i) (hi : i∉I) : i∈J := (mem_union.mp (show i∈I ∪ J by rw [cover];simp)).resolve_left hi
  let F := fun i => if i∈I then P i else Q i
  refine ⟨F,?_,?_⟩
  · intro i _
    by_cases hi : i∈I
    · simp only [F,if_pos hi]
      exact ⟨(hp i hi).1.trans u,giftMono A _ _ _ (filter_subset_filter _ u) (hp i hi).2⟩
    simp only [F,if_neg hi]
    exact ⟨(hq i (nt i hi)).1.trans v,giftMono A _ _ _ (filter_subset_filter _ v) (hq i (nt i hi)).2⟩
  intro i _ j _ ne
  by_cases hi : i∈I <;> by_cases hj : j∈I <;> simp only [F,hi,hj,if_true,if_false]
  · exact dp i hi j hj ne
  · exact clear.mono (hp i hi).1 (hq j (nt j hj)).1
  · exact clear.symm.mono (hq i (nt i hi)).1 (hp j hj).1
  exact dq i (nt i hi) j (nt j hj) ne

abbrev Count (W : Finset V) (p : Fin n → V) (x : V) := (Senders A W p x).card

theorem serve (p : Fin n → V) (hp : Path A p) (U : Finset V)
    (x : Fin t → V) (I : Finset (Fin t)) (big : ∀ i∈I, 2*I.card≤Count A U p (x i)+1) :
    Can A U x (fun _ => 1) I :=
  fromPath A U p hp x I fun i hi => linksOfCount A U p _ (big i hi) (card_pos.mpr ⟨i,hi⟩)

/- The boundary case. All usable lists on the first path agree and
   have even size. The opposite path can be completely unhelpful at
   one site if the first one compensates. -/
theorem firstEven (p : Fin n → V) (r : Fin m → V) (hp : Path A p) (hr : Path A r)
    (W U R : Finset V) (u : U ⊆ W) (v : R ⊆ W) (clear : Disjoint U R)
    (x : Fin t → V) (many : ∀ i,2*t-2≤Count A U p (x i)+Count A R r (x i))
    (fail : ¬Can A W x (fun _ => 1) univ) :
    ∃ h : ℕ, ∃ S : Finset (Fin n), S.card=2*h ∧ (∀ i,Senders A U p (x i)=S) ∧
      ∃ j, 2*h+Count A R r (x j)=2*t-2 := by
  obtain ⟨I,top,bot⟩ := split (fun i => Count A U p (x i))
  let J := univ \ I
  have sz : J.card+I.card=t := by simpa using card_sdiff_add_card_eq_card (subset_univ I)
  have co : I ∪ J=univ := by ext;simp [J]
  have one := serve A p hp U x I top
  have no : ¬Can A R x (fun _ => 1) J :=
    fun good => fail (combine A W U R x _ I J one good u v clear co)
  have non : J.Nonempty := by
    by_contra e
    exact no ⟨fun _ => ∅,by simp [not_nonempty_iff_eq_empty.mp e,Packed]⟩
  have pos := card_pos.mpr non
  have low (i) (hi : i∈J) : Count A U p (x i) ≤ 2*I.card := bot i (mem_sdiff.mp hi).2
  have ample (i) (hi : i∈J) : 2*J.card-2 ≤ Count A R r (x i) := by
    have := many i
    have := low i hi
    omega
  obtain ⟨B,sB,eqB⟩ := rigid A r hr R x J ample no
  have exactR (i) (hi : i∈J) : Count A R r (x i)=2*J.card-2 := by unfold Count;rw [eqB i hi,sB]
  have exactP (i) (hi : i∈J) : Count A U p (x i)=2*I.card := by
    have := many i
    have := exactR i hi
    have := low i hi
    omega
  obtain ⟨j,hj⟩ := non
  have improve (i) (hi : i∈I) : 2*I.card ≤ Count A U p (x i) := by
    by_contra! small
    have ji : j∉I := (mem_sdiff.mp hj).2
    have ij : i∉J := fun h => (mem_sdiff.mp h).2 hi
    let I' := insert j (I.erase i)
    let J' := insert i (J.erase j)
    have si : I'.card = I.card := by
      unfold I'
      rw [card_insert_of_notMem (fun h => ji (mem_erase.mp h).2),card_erase_add_one hi]
    have sj : J'.card = J.card := by
      unfold J'
      rw [card_insert_of_notMem (fun h => ij (mem_erase.mp h).2),card_erase_add_one hj]
    have left : Can A U x (fun _ => 1) I' := by
      apply serve A p hp U x I'
      intro z hz
      rw [si]
      rcases mem_insert.mp hz with rfl|hz
      · have := exactP _ hj;omega
      exact top _ (mem_erase.mp hz).2
    have new : I' ∪ J'=univ := by
      ext z
      have old : z∈I ∪ J := by rw [co];simp
      simp only [I',J',mem_erase,mem_insert,mem_union,mem_univ,iff_true] at old ⊢
      tauto
    have deny : ¬Can A R x (fun _ => 1) J' :=
      fun h => fail (combine A W U R x _ _ _ left h u v clear new)
    have ok (z) (hz : z∈J') : 2*J'.card-2 ≤ Count A R r (x z) := by
      rw [sj]
      rcases mem_insert.mp hz with eq|hz
      · rw [eq]; have := many i;omega
      exact ample _ (mem_erase.mp hz).2
    obtain ⟨E,ct,eq⟩ := rigid A r hr R x J' ok deny
    have wrong : Count A R r (x i)=2*J.card-2 := by
      unfold Count;rw [eq i (mem_insert_self _ _),ct,sj]
    have := many i
    omega
  have step (z) (hz : z∈J) :
      ∃ S : Finset (Fin n), S.card=2*I.card ∧ ∀ i∈insert z I, Senders A U p (x i)=S := by
    have outside := (mem_sdiff.mp hz).2
    have cut := card_erase_add_one hz
    have second := serve A r hr R x (J.erase z) (fun i hi => by
      have := exactR i (mem_erase.mp hi).2
      omega)
    have cover : insert z I ∪ J.erase z=univ := by
      ext a
      have q : a∈I ∪ J := co.symm ▸ mem_univ a
      simp only [mem_union,mem_insert,mem_erase,mem_univ,iff_true] at *
      tauto
    have deny : ¬Can A U x (fun _ => 1) (insert z I) :=
      fun h => fail (combine A W U R x _ _ _ h second u v clear cover)
    have big (i) (hi : i∈insert z I) : 2*(insert z I).card-2 ≤ Count A U p (x i) := by
      rw [card_insert_of_notMem outside]
      rcases mem_insert.mp hi with rfl|hi
      · have := exactP _ hz;omega
      have := improve i hi
      omega
    obtain ⟨S,sz',same⟩ := rigid A p hp U x (insert z I) big deny
    rw [card_insert_of_notMem outside] at sz'
    exact ⟨S,by omega,same⟩
  obtain ⟨S,size,same⟩ := step j hj
  refine ⟨I.card,S,size,?_,j,by have := exactR j hj;omega⟩
  intro i
  by_cases hi : i∈I
  · exact same i (mem_insert_of_mem hi)
  have z : i∈J := mem_sdiff.mpr ⟨mem_univ _,hi⟩
  obtain ⟨T,len,eq⟩ := step i z
  rw [eq i (mem_insert_self _ _)]
  by_cases active : I.Nonempty
  · obtain ⟨k,hk⟩ := active
    exact (eq k (mem_insert_of_mem hk)).symm.trans (same k (mem_insert_of_mem hk))
  have := not_nonempty_iff_eq_empty.mp active
  rw [this,card_empty,mul_zero] at len size
  rw [card_eq_zero.mp len,card_eq_zero.mp size]


/-- The exceptional lists agree separately on EACH donor spine.
    In particular both parts of the common count are even. -/
def Uniform (p : Fin n → V) (r : Fin m → V)
    (U R : Finset V) (x : Fin t → V) :=
  ∃ h k : ℕ, h+k+1=t ∧ ∃ S : Finset (Fin n), ∃ T : Finset (Fin m),
    S.card=2*h ∧ T.card=2*k ∧
    (∀ i, Senders A U p (x i)=S) ∧ (∀ i, Senders A R r (x i)=T)

theorem evenSplit (p : Fin n → V) (r : Fin m → V) (hp : Path A p) (hr : Path A r)
    (W U R : Finset V) (u : U ⊆ W) (v : R ⊆ W) (clear : Disjoint U R)
    (x : Fin t → V) (ht : 0<t)
    (many : ∀ i,2*t-2≤Count A U p (x i)+Count A R r (x i))
    (fail : ¬Can A W x (fun _ => 1) univ) : Uniform A p r U R x := by
  obtain ⟨a,S,ca,sa,j,bill⟩ := firstEven A p r hp hr W U R u v clear x many fail
  obtain ⟨b',T,cb,sb,_⟩ := firstEven A r p hr hp W R U v u clear.symm x
    (fun i => by rw [add_comm];exact many i) fail
  unfold Count at bill
  rw [sb j,cb] at bill
  exact ⟨a,b',by omega,S,T,ca,cb,sa,sb⟩

theorem uniformCost (p : Fin n → V) (r : Fin m → V)
    (U R : Finset V) (x : Fin t → V) (eq : Uniform A p r U R x) (i : Fin t) :
    Count A U p (x i)+Count A R r (x i)=2*t-2 ∧
    Count A U p (x i)%2=0 ∧ Count A R r (x i)%2=0 := by
  obtain ⟨a,b',sz,S,T,ca,cb,sa,sb⟩ := eq
  unfold Count;rw [sa i,sb i,ca,cb];omega

theorem addSpine (p : Fin n → V) (r : Fin m → V) (hp : Path A p) (hr : Path A r)
    (W U R : Finset V) (u : U ⊆ W) (v : R ⊆ W) (clear : Disjoint U R)
    (x : Fin t → V) (ht : 0<t)
    (many : ∀ i,2*t-2≤Count A U p (x i)+Count A R r (x i))
    (extra : (∃ i,2*t-2<Count A U p (x i)+Count A R r (x i)) ∨
      (∃ i, Count A U p (x i)%2=1) ∨ (∃ i j, Senders A U p (x i)≠Senders A U p (x j)) ∨
      (∃ i j, Senders A R r (x i)≠Senders A R r (x j))) :
    Can A W x (fun _ => 1) univ := by
  by_contra fail
  have eq := evenSplit A p r hp hr W U R u v clear x ht many fail
  have bound := uniformCost A _ _ _ _ _ eq
  obtain ⟨_,_,_,S,T,_,_,a,b'⟩ := eq
  rcases extra with ⟨i,hi⟩|⟨i,hi⟩|⟨i,j,hij⟩|⟨i,j,hij⟩
  · exact hi.ne (bound i).1.symm
  · have := (bound i).2.1;omega
  · exact hij ((a i).trans (a j).symm)
  exact hij ((b' i).trans (b' j).symm)

/- Exact decomposition. A slot touches an occupied vertex, or is
   free but lacks the cross-arc, or is usable. No double charging. -/
def Slots (n : ℕ) := univ.filter fun i : Fin n => ∃ j : Fin n, i.val+1=j.val

def Usable (W : Finset V) (p : Fin n → V) :=
  univ.filter fun i => p i∈W ∧ ∃ j : Fin n,i.val+1=j.val ∧ p j∈W

def Block (W : Finset V) (p : Fin n → V) := Slots n \ Usable W p

def Missing (W : Finset V) (p : Fin n → V) (z : V) :=
  (Usable W p).filter fun i => ¬A (p i) z

theorem slotsCard (n : ℕ) : (Slots n).card=n-1 := by
  have eq : (Slots n).image Fin.val=range (n-1) := by
    ext k
    rw [mem_range]
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      omega
    intro h
    exact mem_image.mpr ⟨⟨k,by omega⟩,mem_filter.mpr ⟨mem_univ _,⟨k+1,by omega⟩,rfl⟩,rfl⟩
  have sz := congrArg Finset.card eq
  rw [card_image_of_injective _ Fin.val_injective,card_range] at sz
  exact sz

theorem freeSlots (W : Finset V) (p : Fin n → V) : Usable W p ⊆ Slots n := by
  intro i hi
  obtain ⟨_,j,hj,_⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,j,hj⟩

theorem freeMono {W U : Finset V} (p : Fin n → V) (inc : U ⊆ W) :
    Usable U p ⊆ Usable W p := by
  intro i hi
  obtain ⟨h,j,hj,w⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,inc h,j,hj,inc w⟩

theorem exactCosts (W : Finset V) (p : Fin n → V) (z : V) :
    Count A W p z + (Block W p).card + (Missing A W p z).card=n-1 := by
  have eq : Senders A W p z = (Usable W p).filter fun i => A (p i) z := by
    ext i;simp [Senders,Usable];tauto
  have a := card_filter_add_card_filter_not (s:=Usable W p) (fun i => A (p i) z)
  have b' := card_sdiff_add_card_eq_card (freeSlots W p)
  rw [slotsCard] at b'
  unfold Count Block Missing;rw [eq];omega

/-- The holes caused solely by assigning vertices to the other donor. -/
def Shared (W U : Finset V) (p : Fin n → V) := Usable W p \ Usable U p

theorem exactSplitCosts (W U : Finset V) (p : Fin n → V) (z : V) (sub : U ⊆ W) :
    Count A U p z + (Block W p).card + (Shared W U p).card +
      (Missing A U p z).card=n-1 := by
  have := exactCosts A U p z
  have big := card_sdiff_add_card_eq_card (freeSlots W p)
  have small := card_sdiff_add_card_eq_card (freeSlots U p)
  have same := card_sdiff_add_card_eq_card (freeMono p sub)
  unfold Block at *
  unfold Shared
  omega

/-- Count a collision at the tail first, then charge the successor
    only when its tail was still free. -/
def HeadLoss (W : Finset V) (p : Fin n → V) :=
  (Block W p).filter fun i => p i∈W

def TailLoss (W : Finset V) (p : Fin n → V) :=
  (Block W p).filter fun i => p i∉W

theorem chargeOnce (W : Finset V) (p : Fin n → V) :
    (HeadLoss W p).card+(TailLoss W p).card=(Block W p).card :=
  card_filter_add_card_filter_not _

theorem incident (p : Fin n → V) (hp : Function.Injective p) (W U : Finset V) :
    (Shared W U p).card ≤ 2*((univ.image p ∩ W) \ U).card := by
  let K := (univ.image p ∩ W) \ U
  let X := (Shared W U p).filter fun i => p i∈U
  let Y := (Shared W U p).filter fun i => p i∉U
  have ll : Y.image p ⊆ K := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨mem,off⟩ := mem_filter.mp hi
    have pw := (mem_filter.mp (mem_sdiff.mp mem).1).2.1
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),pw⟩,off⟩
  have tail := card_le_card ll
  rw [card_image_of_injective _ hp] at tail
  have get (i : ↥X) : ∃ j : Fin n, i.val.val+1=j.val ∧ p j∈K := by
    obtain ⟨mem,inU⟩ := mem_filter.mp i.property
    obtain ⟨e,off⟩ := mem_sdiff.mp mem
    obtain ⟨_,j,ij,pw⟩ := (mem_filter.mp e).2
    refine ⟨j,ij,mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),pw⟩,?_⟩⟩
    intro h'
    exact off (mem_filter.mpr ⟨mem_univ _,inU,j,ij,h'⟩)
  choose f hf using get
  let g : ↥X → ↥K := fun i => ⟨p (f i),(hf i).2⟩
  have gi : Function.Injective g := by
    intro i j e
    have eq : f i=f j := hp (congrArg Subtype.val e)
    have := (hf i).1
    have := (hf j).1
    apply Subtype.ext;omega
  have head := Fintype.card_le_of_injective g gi
  rw [Fintype.card_coe,Fintype.card_coe] at head
  have sum : X.card+Y.card=(Shared W U p).card :=
    card_filter_add_card_filter_not (fun i => p i∈U)
  change _ ≤ 2*K.card
  omega


theorem senderSub (p : Fin n → V) (x : V) {U W : Finset V} (sub : U ⊆ W) :
    Senders A U p x ⊆ Senders A W p x := by
  intro i hi
  obtain ⟨iu,arc,j,eq,ju⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,sub iu,arc,j,eq,sub ju⟩

/-- Reserve only endpoints of actual offers for the current sites. -/
def Support (p : Fin n → V) (W : Finset V) (x : Fin t → V) :=
  (univ.image p ∩ W).filter fun v =>
    ∃ z i j, i∈Senders A W p (x z) ∧ i.val+1=j.val ∧ (p i=v ∨ p j=v)

theorem supportSub (p : Fin n → V) (W : Finset V) (x : Fin t → V) :
    Support A p W x ⊆ univ.image p ∩ W := filter_subset _ _

theorem retain (p : Fin n → V) (W : Finset V) (x : Fin t → V) (z) :
    Senders A (Support A p W x) p (x z)=Senders A W p (x z) := by
  apply Subset.antisymm (senderSub A p _ ((supportSub A p W x).trans inter_subset_right))
  intro i e
  obtain ⟨wi,arc,j,ij,wj⟩ := (mem_filter.mp e).2
  exact mem_filter.mpr ⟨mem_univ _,
    mem_filter.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),wi⟩,z,i,j,e,ij,.inl rfl⟩,
    arc,j,ij,mem_filter.mpr ⟨mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),wj⟩,
      z,i,j,e,ij,.inr rfl⟩⟩

/-- An exact count for the supplementary donor, with disjoint
    charges for the receiver, the retained donor, and missing arcs. -/
def Debit (r : Fin m → V) (W K : Finset V) (z : V) :=
  (Block W r).card+(Shared W (W \ K) r).card+(Missing A (W \ K) r z).card

theorem paid (r : Fin m → V) (W K : Finset V) (z : V) :
    Count A (W \ K) r z + Debit A r W K z=m-1 := by
  unfold Debit
  have := exactSplitCosts A W (W \ K) r z sdiff_subset
  omega

omit [DecidableRel A] in
theorem capOverlap (r : Fin m → V) (hr : Path A r) (W K : Finset V) :
    (Shared W (W \ K) r).card ≤ 2*(univ.image r ∩ W ∩ K).card := by
  have h' := incident r hr.1 W (W \ K)
  rw [show (univ.image r ∩ W) \ (W \ K)=univ.image r ∩ W ∩ K by ext;simp;tauto] at h'
  exact h'

/-- A target level asks the new donor to fill only the individual
    shortfall at each site. -/
def Total (p : Fin n → V) (r : Fin m → V) (W : Finset V)
    (x : Fin t → V) (i : Fin t) :=
  Count A W p (x i)+Count A (W \ Support A p W x) r (x i)

theorem fill (p : Fin n → V) (r : Fin m → V) (W : Finset V)
    (x : Fin t → V) (d : ℕ) :
    (∀ i,d ≤ Total A p r W x i) ↔
    ∀ i,Count A W p (x i)<d →
      d-Count A W p (x i)+Debit A r W (Support A p W x) (x i)≤m-1 := by
  unfold Total
  constructor
  · intro top i _
    have := top i
    have := paid A r W (Support A p W x) (x i)
    omega
  intro cover i
  by_cases low : Count A W p (x i)<d
  · have := cover i low
    have := paid A r W (Support A p W x) (x i)
    omega
  omega

theorem raiseMinimum (p : Fin n → V) (r : Fin m → V) (W : Finset V)
    (x : Fin t → V) (j : Fin t) (least : ∀ i, Count A W p (x j) ≤ Count A W p (x i)) :
    (∀ i,Count A W p (x j)<Total A p r W x i) ↔
    ∀ i, Count A W p (x i)=Count A W p (x j) →
      Debit A r W (Support A p W x) (x i) < m-1 := by
  change (∀ i,Count A W p (x j)+1≤Total A p r W x i) ↔ _
  rw [fill]
  constructor
  · intro h' i e
    have := h' i (by omega)
    omega
  intro h' i hi
  have := least i
  have := h' i (by omega)
  omega

theorem combined (p : Fin n → V) (r : Fin m → V) (hp : Path A p) (hr : Path A r)
    (W : Finset V) (x : Fin t → V) (ht : 0<t)
    (many : ∀ i,2*t-2≤Total A p r W x i)
    (fail : ¬Can A W x (fun _ => 1) univ) :
    Uniform A p r W (W \ Support A p W x) x := by
  let U := Support A p W x
  have same (i) : Count A U p (x i)=Count A W p (x i) := congrArg Finset.card (retain A p W x i)
  have big (i) : 2*t-2 ≤ Count A U p (x i)+Count A (W \ U) r (x i) := by
    rw [same];exact many i
  obtain ⟨h,k',size,S,T,cs,ct,ss,st⟩ := evenSplit A p r hp hr W U (W \ U)
    ((supportSub A p W x).trans inter_subset_right) sdiff_subset sdiff_disjoint.symm x ht big fail
  exact ⟨h,k',size,S,T,cs,ct,fun i => (retain A p W x i).symm.trans (ss i),st⟩

/- Instead of reserving the entire support, spend only the two
   endpoints of one supplementary arc on an especially weak site. -/
def Damage (W K : Finset V) (p : Fin n → V) (z : V) :=
  Senders A W p z \ Senders A (W \ K) p z

theorem actualDamage (W K : Finset V) (p : Fin n → V) (hp : Path A p) (z : V) :
    Count A (W \ K) p z+(Damage A W K p z).card=Count A W p z ∧
    (Damage A W K p z).card ≤ (Shared W (W \ K) p).card ∧
    (Shared W (W \ K) p).card ≤ 2*(univ.image p ∩ W ∩ K).card := by
  refine ⟨?_,?_,capOverlap A p hp W K⟩
  · unfold Count Damage
    rw [add_comm]
    exact card_sdiff_add_card_eq_card (senderSub A p z sdiff_subset)
  apply card_le_card
  intro i hi
  obtain ⟨e,off⟩ := mem_sdiff.mp hi
  obtain ⟨wi,arc,cnt⟩ := (mem_filter.mp e).2
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,wi,cnt⟩,?_⟩
  intro now
  obtain ⟨w,b'⟩ := (mem_filter.mp now).2
  exact off (mem_filter.mpr ⟨mem_univ _,w,arc,b'⟩)

theorem rescue (p : Fin n → V) (r : Fin m → V) (hp : Path A p) (hr : Path A r)
    (W : Finset V) (x : Fin t → V) (i : Fin t) (a b' : Fin m)
    (ab : a.val+1=b'.val) (aw : r a∈W) (bw : r b'∈W) (arc : A (r a) (x i))
    (room : ∀ j, j≠i → 2*(t-1)+(Damage A W {r a,r b'} p (x j)).card≤Count A W p (x j)+1) :
    Can A W x (fun _ => 1) univ := by
  apply pivot A r hr W x _ i (mem_univ _) a b' ab aw bw arc
  apply serve A p hp
  intro j hj
  have sz := card_erase_add_one (mem_univ i)
  rw [card_univ,Fintype.card_fin] at sz
  have := room j (mem_erase.mp hj).1
  have := (actualDamage A W {r a,r b'} p hp (x j)).1
  omega


/- The active donors for a first batch may be fixed in advance.
   Extend that packing while keeping the actual occupied vertices. -/
def Fixed (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (U : Fin t → Finset V)
    (J : Finset (Fin t)) :=
  I ⊆ J ∧ ∃ F, Packed A W x d J F ∧ ∀ i∈I,F i=U i

theorem extendMax (irrA : ∀ y, ¬ A y y) (W : Finset V) (x : Fin t → V) (d : Fin t → ℕ)
    (I : Finset (Fin t)) (U : Fin t → Finset V)
    (old : Packed A W x d I U) (fail : ¬Can A W x d univ) :
    ∃ (J : Finset (Fin t)) (F : Fin t → Finset V),
      I ⊆ J ∧ (univ \ J).Nonempty ∧ Packed A W x d J F ∧ (∀ i∈I,F i=U i) ∧
      ∀ i∉J, ∀ y∈W \ J.biUnion F, A y (x i) → (out A (W \ J.biUnion F) y).card < d i := by
  let P := univ.filter (Fixed A W x d I U)
  have init : I∈P := mem_filter.mpr ⟨mem_univ _,Subset.refl _,U,old,fun _ _ => rfl⟩
  obtain ⟨J,hj,large⟩ := P.exists_max_image Finset.card ⟨I,init⟩
  obtain ⟨ij,F,ok,same⟩ := (mem_filter.mp hj).2
  have bad : J≠univ := by rintro rfl;exact fail ⟨F,ok⟩
  have ne : (univ \ J).Nonempty := by
    by_contra empty
    apply bad
    exact Subset.antisymm (subset_univ _) fun z hz =>
      Classical.byContradiction fun n' => empty ⟨z,mem_sdiff.mpr ⟨hz,n'⟩⟩
  refine ⟨J,F,ij,ne,ok,same,?_⟩
  intro i hi y hy edge
  let Z := W \ J.biUnion F
  by_contra! enough
  have irr : ¬A y y := irrA y
  obtain ⟨T,ts,sz⟩ := exists_subset_card_eq enough
  have off : y∉T := fun h' => irr (mem_filter.mp (ts h')).2
  have cheap : insert y T ⊆ Z := insert_subset hy (ts.trans (filter_subset _ _))
  have add := addStar A W x d J F ok i hi (insert y T) (cheap.trans sdiff_subset)
    (makeGift A _ T y (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,edge⟩) off
      (fun _ h' => (mem_filter.mp (ts h')).2) sz)
    (Finset.disjoint_left.mpr fun _ h' => (mem_sdiff.mp (cheap h')).2)
  have new : insert i J∈P := by
    refine mem_filter.mpr ⟨mem_univ _,ij.trans (subset_insert _ _),_,add,fun z hz => ?_⟩
    rw [Function.update_of_ne (fun e : z=i => hi (e ▸ ij hz)),same _ hz]
  have ct := large _ new
  rw [card_insert_of_notMem hi] at ct
  omega

/-- The exceptional site is fixed before choosing ANY additional
    donor. At most 2(d-1) vertices beyond the initial support can
    meet all supplementary arcs for that site. -/
def Cover (W : Finset V) (z : V) (K : Finset V) :=
  ∀ y∈W,A y z → ∀ v∈W,A y v → y∈K ∨ v∈K

include ori in
theorem bottleneck (p : Fin n → V) (hp : Path A p)
    (W : Finset V) (x : Fin t → V) (fail : ¬Can A W x (fun _ => 1) univ) :
    ∃ (I J : Finset (Fin t)) (F : Fin t → Finset V),
      I ⊆ J ∧ (univ \ J).Nonempty ∧ Packed A W x (fun _ => 1) J F ∧
      (∀ i∈I, F i ⊆ Support A p W x) ∧ (∀ i∈I, 2*I.card≤Count A W p (x i)+1) ∧
      ∃ K ⊆ W \ Support A p W x, K.card+2*I.card+2≤2*t ∧
        ∀ i∉J, Count A W p (x i)≤2*I.card ∧
          Cover A (W \ Support A p W x) (x i) K ∧ Cover A W (x i) (J.biUnion F) := by
  let S := Support A p W x
  have sw : S ⊆ W := (supportSub A p W x).trans inter_subset_right
  obtain ⟨I,top,low⟩ := split (fun i => Count A W p (x i))
  obtain ⟨U,valid,pair⟩ := serve A p hp S x I (fun i hi => by
    unfold Count;rw [show Senders A S p (x i)=_ from retain A p W x i];exact top i hi)
  have start : Packed A W x (fun _ => 1) I U :=
    ⟨fun i hi => ⟨(valid i hi).1.trans sw,
      giftMono A _ _ _ (filter_subset_filter _ sw) (valid i hi).2⟩,pair⟩
  obtain ⟨J,F,ij,ne,ok,eq,stop⟩ := extendMax A (fun v => fun h => ori v v h h) W x _ I U start fail
  have incl (i) (hi : i∈I) : F i ⊆ S := by rw [eq _ hi]; exact (valid i hi).1
  let K := (J.biUnion F) \ S
  have whereK : K ⊆ W \ S := by
    intro v hv
    obtain ⟨h',off⟩ := mem_sdiff.mp hv
    obtain ⟨i,hi,q⟩ := mem_biUnion.mp h'
    exact mem_sdiff.mpr ⟨(ok.1 _ hi).1 q,off⟩
  have more : K ⊆ (J \ I).biUnion F := by
    intro v hv
    obtain ⟨h',off⟩ := mem_sdiff.mp hv
    obtain ⟨i,hi,q⟩ := mem_biUnion.mp h'
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun hi' => off (incl _ hi' q)⟩,q⟩
  have fine : Packed A W x (fun _ => 1) (J \ I) F :=
    ⟨fun i hi => ok.1 i (mem_sdiff.mp hi).1,fun i hi j hj =>
      ok.2 i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1⟩
  have cost := (card_le_card more).trans (price A _ _ _ _ _ fine (r:=1) (fun _ _ => le_rfl))
  have eq1 := card_sdiff_add_card_eq_card ij
  have eq2 := card_sdiff_add_card_eq_card (subset_univ J)
  rw [card_univ,Fintype.card_fin] at eq2
  have := card_pos.mpr ne
  refine ⟨I,J,F,ij,ne,ok,incl,top,K,whereK,by omega,?_⟩
  intro i hi
  have cut : Cover A W (x i) (J.biUnion F) := by
    intro y yw a v vw e
    by_contra! none
    have count := stop i hi y (mem_sdiff.mpr ⟨yw,none.1⟩) a
    have pos : 0<(out A (W \ J.biUnion F) y).card := card_pos.mpr
      ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨vw,none.2⟩,e⟩⟩
    omega
  refine ⟨low i (fun z => hi (ij z)),?_,cut⟩
  intro y yw a v vw e
  rcases cut y (mem_sdiff.mp yw).1 a v (mem_sdiff.mp vw).1 e with z|z
  · exact .inl (mem_sdiff.mpr ⟨z,(mem_sdiff.mp yw).2⟩)
  exact .inr (mem_sdiff.mpr ⟨z,(mem_sdiff.mp vw).2⟩)

theorem hitBound (W K : Finset V) (x : V) (cut : Cover A W x K)
    (r : Fin m → V) (hr : Path A r) :
    Count A W r x ≤ (Shared W (W \ K) r).card ∧
    (Shared W (W \ K) r).card ≤ 2*(univ.image r ∩ W ∩ K).card := by
  refine ⟨?_,capOverlap A r hr W K⟩
  apply card_le_card
  intro i hi
  obtain ⟨iw,ix,j,ij,jw⟩ := (mem_filter.mp hi).2
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,iw,j,ij,jw⟩,?_⟩
  intro h'
  obtain ⟨off,k',ik,rest⟩ := (mem_filter.mp h').2
  have eq : k'=j := by omega
  subst k'
  exact (cut _ iw ix _ jw (hr.2 i j ij)).elim (mem_sdiff.mp off).2 (mem_sdiff.mp rest).2


/- A position-free consequence in the chromatic host. E is only for
   counting colours. A may retain BOTH directions of a double edge. -/
variable [Fintype V]

omit [Fintype V] [DecidableRel A] in
theorem occupied (p : Fin c → V) (f : Fin l → V) :
    (univ.image p ∪ univ.image f).card ≤ c+l := by
  have a : (univ.image p).card ≤ c := card_image_le.trans (by simp)
  have b' : (univ.image f).card ≤ l := card_image_le.trans (by simp)
  exact (card_union_le _ _).trans (Nat.add_le_add a b')

omit [DecidableRel A] in
theorem residualChi (K : Finset V) (pay : Paint A K s) (pos : 0<d)
    (chi : ((d+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ¬Paint A (univ \ K) (d-1) := by
  rintro g
  have mix := paintUnion A _ _ g pay
  have all : univ \ K ∪ K = univ := by ext;simp
  rw [all] at mix
  obtain ⟨q,ql,good⟩ := mix
  let z : V → Fin (d+s-1) := fun x => ⟨q x,by have := ql x (mem_univ _);omega⟩
  have low : (fromRel A).Colorable (d+s-1) := by
    refine ⟨SimpleGraph.Coloring.mk z ?_⟩
    intro x y e h'
    have qeq : q x=q y := congrArg Fin.val h'
    rw [fromRel_adj] at e
    exact e.2.elim (fun a => good _ (mem_univ _) _ (mem_univ _) a qeq)
      (fun a => good _ (mem_univ _) _ (mem_univ _) a qeq.symm)
  have := chi.trans low.chromaticNumber_le
  have step : ((d+s : ℕ) : ℕ∞) ≤ ((d+s-1 : ℕ) : ℕ∞) := this
  exact (show ¬d+s≤d+s-1 by omega) (by exact_mod_cast step)

include ori in
theorem freshPath (K : Finset V) (pay : Paint A K s) (pos : 1<d)
    (chi : ((d+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ p : Fin d → V, Path A p ∧ Disjoint (univ.image p) K := by
  have bound := cutChi A ori K pay (r:=d-1) (by omega)
    (by rw [show d-1+1=d by omega];exact chi)
  obtain ⟨p,pi,path,_⟩ := Eight.Nine.longPath (Cut A K) (fun _ _ a b' => ori _ _ a.1 b'.1)
    (c:=d) (by omega) (by omega) bound
  exact ⟨p,cutPath A K p pos ⟨pi,path⟩⟩

/- No overlap is necessary. Removing the actual support can be cheaper
   than reserving the first path. Every unused position pays a vertex. -/
include ori in
theorem thirdPath (q p : Fin c → V) (a : Fin t → Fin c) (f : Fin l → V) (ht : 0<t)
    (chi : ((2*(c+t+l+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    let S := Support A p (Rest q f) (q ∘ a)
    let len := 4*t+l-2+(c-S.card)
    ∃ r : Fin len → V, Path A r ∧ univ.image r ⊆ Rest q f \ S ∧
      Block (Rest q f) r=∅ ∧ Shared (Rest q f) (Rest q f \ S) r=∅ := by
  let S := Support A p (Rest q f) (q ∘ a)
  let K := univ.image q ∪ univ.image f ∪ S
  have cap : S.card ≤ c := (card_le_card ((supportSub A p _ _).trans inter_subset_left)).trans
    (card_image_le.trans (by simp))
  have bill : K.card ≤ c+l+S.card := (card_union_le _ _).trans (Nat.add_le_add_right (occupied q f) _)
  let len := 4*t+l-2+(c-S.card)
  have le : len+K.card ≤ 2*(c+t+l+t)-2 := by unfold len;omega
  obtain ⟨r,hr,off⟩ := freshPath A ori K (paySet A ori _) (d:=len) (by unfold len;omega)
    (le_trans (by exact_mod_cast le) chi)
  have sub : univ.image r ⊆ Rest q f \ S := by
    intro x hx
    have no := Finset.disjoint_left.mp off hx
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun g => no (mem_union_left _ g)⟩,
      fun g => no (mem_union_right _ g)⟩
  have clean : Slots len ⊆ Usable (Rest q f \ S) r := by
    intro i hi
    obtain ⟨j,eq⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_image_of_mem _ (mem_univ _)),j,eq,
      sub (mem_image_of_mem _ (mem_univ _))⟩
  exact ⟨r,hr,sub,sdiff_eq_empty_iff_subset.mpr
    (clean.trans (freeMono _ sdiff_subset)),sdiff_eq_empty_iff_subset.mpr
    ((freeSlots _ _).trans clean)⟩

omit [Fintype V] in
theorem costBranches (W : Finset V) (x : Fin t → V) (w : Fin b → Fin t)
    (onto : Function.Surjective w) (J : Finset (Fin t)) (F : Fin t → Finset V)
    (ok : Packed A W x (Duties w) J F) (z : Fin t) (hz : z∉J) :
    (J.biUnion F).card + Duties w z + 2*(univ \ J).card ≤ t+b+1 := by
  let M := univ \ J
  have zm : z∈M := mem_sdiff.mpr ⟨mem_univ _,hz⟩
  have total : ∑ i,Duties w i=b := by
    have s' := sum_fiberwise univ w (fun _ => (1:ℕ))
    simpa [Duties] using s'
  have splitSum : ∑ i∈J,Duties w i + ∑ i∈M,Duties w i = b := by
    rw [show M=Jᶜ from rfl,sum_add_sum_compl,total]
  have cheap : (J.biUnion F).card ≤ (∑ i∈J,Duties w i) + J.card := by
    have eq : (∑ i∈J,(F i).card) = ∑ i∈J,(Duties w i+1) :=
      sum_congr rfl fun i e => (ok.1 _ e).2.1
    apply card_biUnion_le.trans
    rw [eq,sum_add_distrib];simp
  have all : (M.erase z).card ≤ ∑ i∈M.erase z,Duties w i := by
    calc
      _ = ∑ _i∈M.erase z,(1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        obtain ⟨k',e⟩ := onto i
        exact card_pos.mpr ⟨k',mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have := card_erase_add_one zm
  have := add_sum_erase M (Duties w) zm
  have eq : M.card+J.card=t := by simpa using card_sdiff_add_card_eq_card (subset_univ J)
  change _ + _ + 2*M.card ≤ _
  omega


theorem threeCopy (p : Fin n → V) (r : Fin m → V) (hp : Path A p) (hr : Path A r)
    (q : Fin c → V) (hq : Path A q) (a : Fin t → Fin c) (u : Fin l → Fin c)
    (w : Fin t → Fin t) (onto : Function.Surjective w) (ht : 0<t)
    (f : Fin l → V) (plain : Ends A q u f)
    (many : ∀ i,2*t-2≤Total A p r (Rest q f) (q ∘ a) i)
    (diff : ¬Uniform A p r (Rest q f) (Rest q f \ Support A p (Rest q f) (q ∘ a)) (q ∘ a)) :
    Placed A a u w := by
  apply realize A q hq a u w f plain
  rw [ones w onto]
  by_contra bad
  exact diff (combined A p r hp hr _ _ ht many bad)

omit [Fintype V] in
theorem lossFloor (p : Fin n → V) (r : Fin m → V) (hp : Path A p) (hr : Path A r)
    (W : Finset V) (x : Fin t → V) (ht : 0<t) (hm : 1≤m)
    (fail : ¬Can A W x (fun _ => 1) univ)
    (clear : Block W r=∅) (free : Shared W (W \ Support A p W x) r=∅) :
    Uniform A p r W (W \ Support A p W x) x ∨
    ∃ i, m+1+Count A W p (x i) < 2*t+(Missing A (W \ Support A p W x) r (x i)).card := by
  by_cases many : ∀ i,2*t-2≤Total A p r W x i
  · exact Or.inl (combined A p r hp hr W x ht many fail)
  push Not at many
  obtain ⟨i,small⟩ := many
  have eq := exactSplitCosts A W (W \ Support A p W x) r (x i) sdiff_subset
  rw [clear,free,card_empty] at eq
  unfold Total at small
  exact Or.inr ⟨i,by omega⟩

/- A can retain double edges. E is any asymmetric spanning subrelation
   with a sufficient chromatic number. -/
theorem desert (irr : ∀ v, ¬A v v) (E : V → V → Prop) [DecidableRel E]
    (asym : ∀ x y,E x y → ¬E y x) (sub : ∀ x y,E x y → A x y)
    (q : Fin c → V) (a : Fin t → Fin c) (f : Fin l → V)
    (w : Fin b → Fin t) (onto : Function.Surjective w)
    (I : Finset (Fin t)) (U : Fin t → Finset V)
    (old : Packed A (Rest q f) (q ∘ a) (Duties w) I U)
    (fail : ¬Can A (Rest q f) (q ∘ a) (Duties w) univ)
    (chi : ((2*(c+t+l+b)-2 : ℕ) : ℕ∞) ≤ (fromRel E).chromaticNumber) :
    ∃ (J : Finset (Fin t)) (F : Fin t → Finset V) (z : Fin t) (H : Finset V),
      I ⊆ J ∧ Packed A (Rest q f) (q ∘ a) (Duties w) J F ∧ (∀ i∈I,F i=U i) ∧
      z∉J ∧ (∀ i∉J, Duties w i ≤ Duties w z) ∧ H ⊆ Rest q f \ J.biUnion F ∧
      (∀ i∉J, ∀ y∈H, ¬A y (q (a i))) ∧
      ¬Paint E H (c+t+l+b-Duties w z+2*(univ \ J).card-3) := by
  obtain ⟨J,F,ij,ne,ok,same,stop⟩ :=
    extendMax A irr _ _ _ I U old fail
  let M := univ \ J
  obtain ⟨z,hz,maxz⟩ := M.exists_max_image (Duties w) ne
  have zj := (mem_sdiff.mp hz).2
  let D := Duties w z
  have pos : 0<D := by
    obtain ⟨g,hg⟩ := onto z
    exact card_pos.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  let K := univ.image q ∪ univ.image f ∪ J.biUnion F
  let Z := Rest q f \ J.biUnion F
  let Y := Z.filter fun y => ∃ i∈M,A y (q (a i))
  have low (y) (hy : y∈Y) : (out E Y y).card < D := by
    obtain ⟨yy,i,hi,hit⟩ := mem_filter.mp hy
    have inc : out E Y y ⊆ out A Z y := fun _ h =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,sub _ _ (mem_filter.mp h).2⟩
    exact lt_of_le_of_lt (card_le_card inc) (lt_of_lt_of_le
      (stop i (mem_sdiff.mp hi).2 y yy hit) (maxz i hi))
  have paint := colorCost E Y (sparseContact E asym Y pos low) (fun v h => asym v v h h)
  have mix := paintUnion E K Y (paySet E asym K) paint
  let H := univ \ (K ∪ Y)
  have off (y) (hy : y∈H) : y∈Z ∧ y∉Y := by
    simp only [H,K,Z,Rest,mem_sdiff,mem_univ,mem_union,not_or,true_and] at hy ⊢
    tauto
  refine ⟨J,F,z,H,ij,ok,same,zj,fun i hi => maxz i (mem_sdiff.mpr ⟨mem_univ _,hi⟩),
    fun _ hy => (off _ hy).1,?_,?_⟩
  · intro i hi y hy hit
    exact (off y hy).2 (mem_filter.mpr ⟨(off y hy).1,i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,hit⟩)
  have paidK : K.card ≤ c+l+(J.biUnion F).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (occupied q f) _)
  have bill : (J.biUnion F).card + D + 2*M.card ≤ t+b+1 := costBranches A _ _ w onto J F ok z zj
  have nz : 0<M.card := card_pos.mpr ne
  let L := c+t+l+b-D+2*M.card-2
  have hc := (a z).isLt
  have lp : 0<L := by unfold L; omega
  have cost : L+(K.card+(2*D-1)) ≤ 2*(c+t+l+b)-2 := by unfold L;omega
  have result := residualChi E _ mix lp (le_trans (by exact_mod_cast cost) chi)
  exact result


/-- A sufficient colour budget to build the receiving path with
    all direct leaves, staying off an exceptional set. -/
def Need (c l : ℕ) := if l=0 then c else 2*c+2*l-2

include ori in
theorem receiver (X : Finset V) (pay : Paint A X s) (hc : 1<c) (u : Fin l → Fin c)
    (chi : ((Need c l+s : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ (q : Fin c → V) (f : Fin l → V),
      Path A q ∧ Ends A q u f ∧ Disjoint (univ.image q) X ∧ Disjoint (univ.image f) X := by
  have le : c≤Need c l := by unfold Need;split <;> omega
  let n := Need c l-1
  have eq : n+1=Need c l := by unfold n;omega
  have high := cutChi A ori X pay (r:=n) (by omega) (by rw [eq];exact chi)
  let R := Cut A X
  obtain ⟨q,qi,edge,slots⟩ := Eight.Nine.longPath R (fun _ _ h e => ori _ _ h.1 e.1)
    (c:=c) (by omega) (by omega) high
  obtain ⟨path,off⟩ := cutPath A X q hc ⟨qi,edge⟩
  let L := fun z => inc R univ (q (u z)) \ univ.image q
  have many (z) : l ≤ (L z).card := by
    let i := u z
    let I := univ.filter fun j : Fin c => j.val < i.val ∧ R (q j) (q i)
    have sub : I.image Fin.val ⊆ range i.val := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (mem_filter.mp hj).2.1
    have cap := card_le_card sub
    rw [card_image_of_injective _ Fin.val_injective,card_range] at cap
    have ix : (I.image q ∩ univ.image q).card ≤ i.val :=
      (card_le_card inter_subset_left).trans (card_image_le.trans cap)
    have cost : n+1 ≤ 2*(L z).card+(c-i.val)+2*i.val :=
      (slots _ Subset.rfl i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 ix) _)
    have lm := z.isLt
    have hi := i.isLt
    rw [eq,Need,if_neg (show l≠0 by omega)] at cost
    omega
  have hall (J : Finset (Fin l)) : J.card ≤ (J.biUnion L).card := by
    by_cases ne : J.Nonempty
    · obtain ⟨z,hz⟩ := ne
      have ct : J.card ≤ l := by simpa using card_le_univ J
      exact (ct.trans (many z)).trans (card_le_card fun _ h => mem_biUnion.mpr ⟨z,hz,h⟩)
    simp [not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f,fi,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  have use (z) : R (f z) (q (u z)) := (mem_filter.mp (mem_sdiff.mp (good z)).1).2
  refine ⟨q,f,path,⟨fi,fun i => ⟨(mem_sdiff.mp (good i)).2,(use i).1⟩⟩,off,
    Finset.disjoint_left.mpr ?_⟩
  intro v hv
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  exact (use z).2.1

/-- Vertices that cannot be parents of x in the original digraph. -/
noncomputable def Avoid (D : Digraph V) (x : V) :=
  univ.filter fun y => y≠x ∧ ¬D.Adj x y

def Cheap (D : Digraph V) (X : Finset V) (s : ℕ) :=
  (fromRel (fun x y : ↥X => D.Adj x.val y.val)).Colorable s

theorem safeCopy (D : Digraph V) (ht : 0<t) {sep : Bool}
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (shape : Full c t l b sep T)
    (X : Finset V) (exc : Cheap D X s) (room : Need c l+s ≤ 2*k-2)
    (safe : ∀ x∉X, Cheap D (Avoid D x) (k-(b-t+1)-1)) :
    ContainsSubdigraph D T := by
  classical
  by_cases small : c≤1
  · exact shortSpine D ht chi T (.inl shape) (by omega)
  obtain ⟨tb,hc,sz,_⟩ := sizes T shape ht
  obtain ⟨iso,a,u,w,_,onto,arcs⟩ := shape
  obtain ⟨E,asym,sub,eq⟩ := Density.pruneHost (rev D)
  have es (x y) (e : E.Adj x y) : D.Adj y x := sub _ _ e
  have irr (x) (e : E.Adj x x) := asym x x e e
  rw [←mirror D,←eq] at chi
  have px := reversePaint E.Adj es irr X exc
  obtain ⟨q,f,path,ends,off,_⟩ := receiver E.Adj asym X px (by omega) u
    (le_trans (by exact_mod_cast room) chi)
  let B := fun y x => y≠x ∧ D.Adj x y
  have inc (x y) (e : E.Adj x y) : B x y := ⟨by rintro rfl;exact irr x e,es _ _ e⟩
  have init : Packed B (Rest q f) (q ∘ a) (Duties w) ∅ (fun _ => ∅) :=
    ⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩
  by_contra miss
  have no : ¬Can B (Rest q f) (q ∘ a) (Duties w) univ := by
    intro ok
    obtain ⟨g,gi,ga⟩ := realize B q ⟨path.1,fun i j e => inc _ _ (path.2 i j e)⟩ a u w f
      ⟨ends.1,fun i => ⟨(ends.2 i).1,inc _ _ (ends.2 i).2⟩⟩ ok
    exact miss ⟨g ∘ iso,gi.comp iso.injective,fun x y e => (ga _ _ (arcs _ _ e)).2⟩
  rw [show k=c+t+l+b by omega] at chi
  obtain ⟨J,F,z,H,_,_,_,zj,_,inside,omitArcs,high⟩ :=
    desert B (fun _ h => h.1 rfl) E.Adj asym inc q a f w onto _ _ init no chi
  have free := Finset.disjoint_left.mp off (mem_image_of_mem q (mem_univ (a z)))
  have pay := reversePaint E.Adj es irr _ (safe _ free)
  have contained : H ⊆ Avoid D (q (a z)) := by
    intro y hy
    have diff : y≠q (a z) := by
      rintro rfl
      exact (mem_sdiff.mp (mem_sdiff.mp (inside hy)).1).2
        (mem_union_left _ (mem_image_of_mem q (mem_univ _)))
    exact mem_filter.mpr ⟨mem_univ _,diff,fun h => omitArcs z zj y hy ⟨diff,h⟩⟩
  have cap : Duties w z≤b-t+1 := loadLimit w onto z
  have pos : 0<(univ \ J).card := card_pos.mpr ⟨z,mem_sdiff.mpr ⟨mem_univ _,zj⟩⟩
  exact high (paySubset E.Adj _ _ contained pay (by omega))


/-- A common arc is needed only at the sites still below the target.
    Take their common predecessors in the unused pool. -/
def Common (p : Fin n → V) (W : Finset V) (x : Fin t → V) (d : ℕ) :=
  (W \ Support A p W x).filter fun y => ∀ i, Count A W p (x i)<d → A y (x i)

include ori in
omit [Fintype V] in
theorem boost (p : Fin n → V) (W : Finset V) (x : Fin t → V) (s d : ℕ)
    (pos : 0<s) (gap : ∀ i, d ≤ Count A W p (x i)+s)
    (rich : ¬Paint A (Common A p W x d) s) :
    ∃ r : Fin (s+1) → V, Path A r ∧ univ.image r ⊆ W \ Support A p W x ∧
      ∀ i, d ≤ Total A p r W x i := by
  let H := Common A p W x d
  have chi := restrictedChi A ori H pos (fun h => rich (paintFrom A _ h))
  let R := fun a b : ↥H => A a.val b.val
  obtain ⟨g,gi,ge,_⟩ := Eight.Nine.longPath R (fun _ _ => ori _ _)
    (c:=s+1) (by omega) le_rfl chi
  let r := fun j => (g j).val
  have good (j) : r j∈H := (g j).property
  have free (j) : r j∈W \ Support A p W x := (mem_filter.mp (good j)).1
  refine ⟨r,⟨fun i j e => gi (Subtype.ext e),ge⟩,
    image_subset_iff.mpr (fun j _ => free j),?_⟩
  intro i
  unfold Total
  by_cases low : Count A W p (x i)<d
  · have sub : Slots (s+1) ⊆ Senders A (W \ Support A p W x) r (x i) := by
      intro j hj
      obtain ⟨k',eq⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,free j,(mem_filter.mp (good j)).2 i low,k',eq,free k'⟩
    have sz := card_le_card sub
    rw [slotsCard] at sz
    have := gap i
    unfold Count at *
    omega
  omega

/- A two-vertex donor can improve every tied minimum precisely
    when one common origin has a free successor. -/
omit [Fintype V] in
theorem oneStep (irr : ∀ v, ¬A v v) (p : Fin n → V) (W : Finset V)
    (x : Fin t → V) (d : ℕ) (gap : ∀ i,d≤Count A W p (x i)+1)
    (weak : ∃ i, Count A W p (x i)<d) :
    (∃ r : Fin 2 → V, Path A r ∧ ∀ i, d≤Total A p r W x i) ↔
    ∃ y∈Common A p W x d, ∃ z∈W \ Support A p W x, A y z := by
  let U := W \ Support A p W x
  constructor
  · rintro ⟨r,hr,many⟩
    have use (i) (hi : Count A W p (x i)<d) :
        r 0∈U ∧ A (r 0) (x i) ∧ r 1∈U := by
      have z : d≤ Count A W p (x i)+Count A U r (x i) := many i
      have ne : 0<Count A U r (x i) := by omega
      obtain ⟨a,ha⟩ := card_pos.mp ne
      obtain ⟨free,hit,b',eq,last⟩ := (mem_filter.mp ha).2
      have aa : a=0 := by omega
      have bb : b'=1 := by omega
      subst a;subst b'
      exact ⟨free,hit,last⟩
    obtain ⟨i,hi⟩ := weak
    exact ⟨r 0,mem_filter.mpr ⟨(use i hi).1,fun j hj => (use j hj).2.1⟩,
      r 1,(use i hi).2.2,hr.2 0 1 rfl⟩
  rintro ⟨y,hy,z,hz,e⟩
  let r := fun i : Fin 2 => if i=0 then y else z
  have ne : y≠z := by rintro rfl; exact irr y e
  have a : r 0=y := rfl
  have b' : r 1=z := by simp [r]
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · intro i j eq
    by_cases h : i=j
    · exact h
    exfalso
    have either : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by omega
    rcases either with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ne (a.symm.trans (eq.trans b'))
    exact ne (a.symm.trans (eq.symm.trans b'))
  · intro i j eq
    rw [show i=0 by omega,show j=1 by omega,a,b'];exact e
  intro i
  change d≤Count A W p (x i)+Count A U r (x i)
  by_cases hi : Count A W p (x i)<d
  · have one : 0<Count A U r (x i) := by
      apply card_pos.mpr
      refine ⟨0,mem_filter.mpr ⟨mem_univ _,?_,?_,1,rfl,?_⟩⟩
      · rw [a];exact (mem_filter.mp hy).1
      · rw [a];exact (mem_filter.mp hy).2 i hi
      rw [b'];exact hz
    have := gap i;omega
  omega


/-- Refuse only vertices that miss a cross-arc to a deficient
    site, after the overlap has already been paid. -/
def Holes (p : Fin n → V) (W : Finset V) (x : Fin t → V) (d : ℕ) :=
  (W \ Support A p W x).filter fun y => ∃ i, Count A W p (x i)<d ∧ ¬A y (x i)

include ori in
theorem liftAtCost (p q : Fin c → V) (f : Fin l → V) (a : Fin t → Fin c)
    (ht : 0<t) (d m : ℕ) (pos : 0<m)
    (gap : ∀ i,d≤Count A (Rest q f) p (q (a i))+m)
    (holes : Paint A (Holes A p (Rest q f) (q ∘ a) d) s)
    (room : m+1+s ≤ 4*t+l-2+(c-(Support A p (Rest q f) (q ∘ a)).card))
    (chi : ((2*(c+t+l+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ r : Fin (m+1) → V, Path A r ∧
      univ.image r ⊆ Rest q f \ Support A p (Rest q f) (q ∘ a) ∧
      ∀ i,d≤Total A p r (Rest q f) (q ∘ a) i := by
  let W := Rest q f
  let x := q ∘ a
  let S := Support A p W x
  let K := univ.image q ∪ univ.image f ∪ S
  let Y := Holes A p W x d
  apply boost A ori p W x m d pos gap
  have cap : S.card ≤ c := (card_le_card ((supportSub A p _ _).trans inter_subset_left)).trans
    (card_image_le.trans (by simp))
  have bill : K.card ≤ c+l+S.card := (card_union_le _ _).trans (Nat.add_le_add_right (occupied q f) _)
  change m+1+s ≤ 4*t+l-2+(c-S.card) at room
  have cost : m+1+(K.card+s) ≤ 2*(c+t+l+t)-2 := by omega
  have paint := paintUnion A K Y (paySet A ori K) holes
  have no := residualChi A _ paint (Nat.succ_pos m) (le_trans (by exact_mod_cast cost) chi)
  intro wrong
  apply no
  refine paySubset A _ _ ?_ wrong le_rfl
  intro v hv
  obtain ⟨off,ok⟩ := not_or.mp (fun h => (mem_sdiff.mp hv).2 (mem_union.mpr h))
  have free : v∈W \ S := mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,fun e => off (mem_union_left _ e)⟩,fun e => off (mem_union_right _ e)⟩
  refine mem_filter.mpr ⟨free,?_⟩
  intro i hi
  by_contra bad
  exact ok (mem_filter.mpr ⟨free,i,hi,bad⟩)

include ori in
theorem gainCopy (p q : Fin c → V) (hp : Path A p) (hq : Path A q)
    (a : Fin t → Fin c) (u : Fin l → Fin c) (f : Fin l → V) (plain : Ends A q u f)
    (w : Fin t → Fin t) (onto : Function.Surjective w) (ht : 0<t)
    (m : ℕ) (pos : 0<m) (gap : ∀ i, 2*t-1≤Count A (Rest q f) p (q (a i))+m)
    (holes : Paint A (Holes A p (Rest q f) (q ∘ a) (2*t-1)) s)
    (room : m+1+s ≤ 4*t+l-2+(c-(Support A p (Rest q f) (q ∘ a)).card))
    (chi : ((2*(c+t+l+t)-2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Placed A a u w := by
  obtain ⟨r,hr,_,large⟩ := liftAtCost A ori p q f a ht (2*t-1) m pos gap holes room chi
  apply threeCopy A p r hp hr q hq a u w onto ht f plain (fun i => by have := large i;omega)
  intro bad
  let i : Fin t := ⟨0,ht⟩
  have eq := (uniformCost A _ _ _ _ _ bad i).1
  have := large i
  unfold Total at this
  omega

#print axioms quota
#print axioms split
#print axioms combine
#print axioms serve
#print axioms firstEven
#print axioms evenSplit
#print axioms uniformCost
#print axioms addSpine
#print axioms slotsCard
#print axioms freeSlots
#print axioms freeMono
#print axioms exactCosts
#print axioms exactSplitCosts
#print axioms chargeOnce
#print axioms incident
#print axioms senderSub
#print axioms supportSub
#print axioms retain
#print axioms paid
#print axioms capOverlap
#print axioms fill
#print axioms raiseMinimum
#print axioms combined
#print axioms actualDamage
#print axioms rescue
#print axioms extendMax
#print axioms bottleneck
#print axioms hitBound
#print axioms occupied
#print axioms residualChi
#print axioms freshPath
#print axioms thirdPath
#print axioms costBranches
#print axioms threeCopy
#print axioms lossFloor
#print axioms desert
#print axioms receiver
#print axioms safeCopy
#print axioms boost
#print axioms oneStep
#print axioms liftAtCost
#print axioms gainCopy
end BurrP1.Twin.Spine.Multi.Seven.Many.Free.Switch.Rebuild.Exchange.Third
