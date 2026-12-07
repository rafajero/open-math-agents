import Bounds
namespace Sumner.Round55
abbrev Edges := List (ℕ × ℕ)
def flipEdge (b : Bool) (a c : ℕ) := if b then (c,a) else (a,c)
structure Move where
  ren : List ℕ
  flip : Bool
  deriving Inhabited
def Move.atV (p : Move) (x : ℕ) := p.ren[x]?.getD 0
def Move.edge (p : Move) (x y : ℕ) := flipEdge p.flip (p.atV x) (p.atV y)
def Move.key (p : Move) (x : ℕ) := 2*p.atV (x/2)+(if p.flip then 1-x%2 else x%2)
def Move.valid (p : Move) (m : ℕ) (E F : Edges) : Bool :=
  decide (p.ren.length=m ∧ p.ren.Nodup) && p.ren.all (· < m) &&
    (List.range m).all (fun i => (List.range m).all fun j =>
      E.contains (i,j) == F.contains (p.edge i j))
def codeKeys (l : List ℕ) := l.foldl (fun a x => 16*a+x) 0
def unpackKeys (v : ℕ) : List ℕ := [v/65536%16,v/4096%16,v/256%16,v/16%16,v%16]
def sorted (l : List ℕ) := l.insertionSort (· ≤ ·)
inductive Keys where
  | nil
  | node (v : ℕ) (left right : Keys)
  deriving Inhabited
def Keys.find (v : ℕ) : Keys → Option ℕ
  | .nil => none
  | .node a l r => if v=a then some a else if v<a then l.find v else r.find v
structure Book where
  arcs : Edges
  moves : List Move
  rows : Keys
  deriving Inhabited
def words (limit : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | k+1,lo => (List.range (limit-lo)).flatMap fun j =>
      (words limit k (lo+j)).map ((lo+j)::·)
def tips (m : ℕ) (E : Edges) := (List.range m).filter fun i => (E.filter fun e => e.1==i || e.2==i).length==1
def filled (ends tags : List ℕ) := ends.all (fun i => tags.any fun z => z/2==i)
def Book.hit (bk : Book) (tags : List ℕ) (p : Move) : Bool :=
  let z := sorted (tags.map p.key)
  ((bk.rows.find (codeKeys z)).map unpackKeys)==some z

def Book.covers (bk : Book) (m : ℕ) : Bool :=
  bk.moves.all (fun p => p.valid m bk.arcs bk.arcs) &&
    (words (2*m) 5 0).all (fun tags => !filled (tips m bk.arcs) tags || bk.moves.any (bk.hit tags))

def grow (E : Edges) (m tag : ℕ) : Edges := flipEdge (decide (tag%2=1)) (tag/2) m :: E
def coreWords : ℕ → List Edges
  | 0 => [[]]
  | k+1 => (coreWords k).flatMap fun E => (List.range (2*(k+1))).map fun tag => grow E (k+1) tag

theorem memWords (tags : List ℕ) (lo limit : ℕ) (order : tags.Pairwise (·≤·))
    (bounds : ∀ x∈tags,lo≤x ∧ x<limit) : tags∈words limit tags.length lo := by
  induction tags generalizing lo with
  | nil => simp [words]
  | cons x xs ih =>
    have hx := bounds x (by simp)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    simp only [List.length_cons,words,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨x-lo,by omega,xs,?_,?_⟩
    · rw [show lo+(x-lo)=x by omega]
      exact ih x tail (fun y hy => ⟨first y hy,(bounds y (by simp [hy])).2⟩)
    · simp [show lo+(x-lo)=x by omega]

theorem readRows {bk : Book} {m : ℕ} (ok : bk.covers m=true) (keys : List ℕ)
    (len : keys.length=5) (order : keys.Pairwise (·≤·)) (bound : ∀ x∈keys,x<2*m)
    (ends : filled (tips m bk.arcs) keys=true) :
    ∃ p : Move, p.valid m bk.arcs bk.arcs=true ∧ ∃ v, bk.rows.find v=some v ∧
      unpackKeys v=sorted (keys.map p.key) := by
  obtain ⟨all,cover⟩ := Bool.and_eq_true_iff.mp ok
  have mem := memWords keys 0 (2*m) order (fun x hx => ⟨Nat.zero_le _,bound x hx⟩)
  rw [len] at mem
  have h := List.all_eq_true.mp cover keys mem
  simp only [ends,Bool.not_true,Bool.false_or] at h
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  refine ⟨p,List.all_eq_true.mp all p hp,?_⟩
  let z := sorted (keys.map p.key)
  change ((bk.rows.find (codeKeys z)).map unpackKeys == some z)=true at h
  have e := eq_of_beq h
  cases hh : bk.rows.find (codeKeys z) with
  | none => simp [hh] at e
  | some v =>
    have self (a : ℕ) (r : Keys) : ∀ {v},r.find a=some v → a=v := by
      induction r with
      | nil => simp [Keys.find]
      | node i l r ih jh =>
        intro w h
        simp only [Keys.find] at h
        split at h <;> rename_i cond
        · simpa only [cond,Option.some.injEq] using h
        · split at h
          · exact ih h
          · exact jh h
    exact ⟨v,self _ _ hh ▸ hh,by simpa [hh] using e⟩
end Sumner.Round55
