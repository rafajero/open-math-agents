import Book00
import Book01
import Book02
import Book03
import Book04
import Book05
import Book06
import Book07
import Book08
import Book09
import Book10
import Book11
import Book12
import Book13
import Book14
import Book15
import Book16
import Book17
import Book18
import Book19
import Book20
import Book21
import Book22
import Book23
import Book24
import Book25
import Book26
import Book27
import Book28
import Book29
import Book30
import Book31
import Book32
import Book33
import Book34
import Book35
import Book36
import Book37
import Book38
import Book39
import Book40
import Book41
import Book42
import Book43
import Book44
import Book45
import Book46
import Book47
import Book48
import Book49
import Book50
import Book51
import Book52
import Book53
import Book54
import Book55
import Book56
import Book57
import Book58
import Book59
import Book60
import Book61
import Book62
import Book63
import CoreComplete
import Cover
namespace Sumner.Round55
def book : ℕ → Book
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => b8
  | 9 => b9
  | 10 => b10
  | 11 => b11
  | 12 => b12
  | 13 => b13
  | 14 => b14
  | 15 => b15
  | 16 => b16
  | 17 => b17
  | 18 => b18
  | 19 => b19
  | 20 => b20
  | 21 => b21
  | 22 => b22
  | 23 => b23
  | 24 => b24
  | 25 => b25
  | 26 => b26
  | 27 => b27
  | 28 => b28
  | 29 => b29
  | 30 => b30
  | 31 => b31
  | 32 => b32
  | 33 => b33
  | 34 => b34
  | 35 => b35
  | 36 => b36
  | 37 => b37
  | 38 => b38
  | 39 => b39
  | 40 => b40
  | 41 => b41
  | 42 => b42
  | 43 => b43
  | 44 => b44
  | 45 => b45
  | 46 => b46
  | 47 => b47
  | 48 => b48
  | 49 => b49
  | 50 => b50
  | 51 => b51
  | 52 => b52
  | 53 => b53
  | 54 => b54
  | 55 => b55
  | 56 => b56
  | 57 => b57
  | 58 => b58
  | 59 => b59
  | 60 => b60
  | 61 => b61
  | 62 => b62
  | 63 => b63
  | _ => default
private theorem readID5 (i : ℕ) (hi : coreID 5 i=true) : (book i).arcs=coreArcs i ∧ (book i).covers 5=true := by
  simp [coreID] at hi
  have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,ok0⟩
  · exact ⟨rfl,ok1⟩
  · exact ⟨rfl,ok2⟩
  · exact ⟨rfl,ok3⟩
  · exact ⟨rfl,ok4⟩
  · exact ⟨rfl,ok5⟩
  · exact ⟨rfl,ok6⟩
  · exact ⟨rfl,ok7⟩
  · exact ⟨rfl,ok8⟩
  · exact ⟨rfl,ok9⟩
  · exact ⟨rfl,ok10⟩
  · exact ⟨rfl,ok11⟩
  · exact ⟨rfl,ok12⟩
  · exact ⟨rfl,ok13⟩
  · exact ⟨rfl,ok14⟩
theorem catalog_10 {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (tree : SumnerUniversalTournamentConjecture.IsOrientedTree D) (size : Fintype.card W=10)
    (five : (Sumner.Eight.Helpers.leaves D).card=5) :
    ∃ (i v : ℕ),coreID 5 i=true ∧ (book i).rows.find v=some v ∧ IsRow D 5 (book i) v := by
  obtain ⟨bk,v,⟨i,hi,rfl⟩,mem,iso⟩ := coverOf D tree (k:=4) size five
    (Good:=fun bk => ∃ i,coreID 5 i=true ∧ bk=book i) (by
      intro E h
      obtain ⟨i,hi,p,hp⟩ := cores5 E h
      have info := readID5 i hi
      exact ⟨book i,p,info.1.symm ▸ hp,info.2,i,hi,rfl⟩)
  exact ⟨i,v,hi,mem,iso⟩
private theorem readID6 (i : ℕ) (hi : coreID 6 i=true) : (book i).arcs=coreArcs i ∧ (book i).covers 6=true := by
  simp [coreID] at hi
  have casesI : i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 := by omega
  rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,ok15⟩
  · exact ⟨rfl,ok16⟩
  · exact ⟨rfl,ok17⟩
  · exact ⟨rfl,ok18⟩
  · exact ⟨rfl,ok19⟩
  · exact ⟨rfl,ok20⟩
  · exact ⟨rfl,ok21⟩
  · exact ⟨rfl,ok22⟩
  · exact ⟨rfl,ok23⟩
  · exact ⟨rfl,ok24⟩
  · exact ⟨rfl,ok25⟩
  · exact ⟨rfl,ok26⟩
  · exact ⟨rfl,ok27⟩
  · exact ⟨rfl,ok28⟩
  · exact ⟨rfl,ok29⟩
  · exact ⟨rfl,ok30⟩
  · exact ⟨rfl,ok31⟩
  · exact ⟨rfl,ok32⟩
  · exact ⟨rfl,ok33⟩
  · exact ⟨rfl,ok34⟩
  · exact ⟨rfl,ok35⟩
  · exact ⟨rfl,ok36⟩
  · exact ⟨rfl,ok37⟩
  · exact ⟨rfl,ok38⟩
  · exact ⟨rfl,ok39⟩
  · exact ⟨rfl,ok40⟩
  · exact ⟨rfl,ok41⟩
  · exact ⟨rfl,ok42⟩
  · exact ⟨rfl,ok43⟩
  · exact ⟨rfl,ok44⟩
  · exact ⟨rfl,ok45⟩
  · exact ⟨rfl,ok46⟩
  · exact ⟨rfl,ok47⟩
  · exact ⟨rfl,ok48⟩
  · exact ⟨rfl,ok49⟩
  · exact ⟨rfl,ok50⟩
  · exact ⟨rfl,ok51⟩
  · exact ⟨rfl,ok52⟩
  · exact ⟨rfl,ok53⟩
  · exact ⟨rfl,ok54⟩
  · exact ⟨rfl,ok55⟩
  · exact ⟨rfl,ok56⟩
  · exact ⟨rfl,ok57⟩
  · exact ⟨rfl,ok58⟩
  · exact ⟨rfl,ok59⟩
  · exact ⟨rfl,ok60⟩
  · exact ⟨rfl,ok61⟩
  · exact ⟨rfl,ok62⟩
  · exact ⟨rfl,ok63⟩
theorem catalog_11 {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (tree : SumnerUniversalTournamentConjecture.IsOrientedTree D) (size : Fintype.card W=11)
    (five : (Sumner.Eight.Helpers.leaves D).card=5) :
    ∃ (i v : ℕ),coreID 6 i=true ∧ (book i).rows.find v=some v ∧ IsRow D 6 (book i) v := by
  obtain ⟨bk,v,⟨i,hi,rfl⟩,mem,iso⟩ := coverOf D tree (k:=5) size five
    (Good:=fun bk => ∃ i,coreID 6 i=true ∧ bk=book i) (by
      intro E h
      obtain ⟨i,hi,p,hp⟩ := cores6 E h
      have info := readID6 i hi
      exact ⟨book i,p,info.1.symm ▸ hp,info.2,i,hi,rfl⟩)
  exact ⟨i,v,hi,mem,iso⟩
end Sumner.Round55
