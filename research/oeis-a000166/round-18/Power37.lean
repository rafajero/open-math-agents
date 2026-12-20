import Result17
import Census
namespace A000166.Quad.R18
open R13 R14 R15 R16

def sq1369 := 0x165e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9ab2f108f4d5978847a6acbc423d3565e211e9b
def row1369 := 0x93b451db549da28edaa4ed1476d52768a3b6a93b451db549da28edaa4ed1476d52768a3b6a93b451db549da28edaa4ed1476d52768a3b6a93b451db549da28edaa4ed1476d52768a3b6a93b451db549da28edaa4ed1476d52768a3b6a93b451db549da28edaa4ed1476d52768a3b6a93b451db549fa28edaa4ed1476d52768a3b6a93b451db549da28edaa4ed147ed52768a3b6a93b451db549da28edaa4ed1476d52768a3b6a93b451db7
def f1369 : Filter := ⟨545,104,371,79,666,0x36b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddbdf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7d⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem index1369 (n a : ℕ) (he : Even n) (hs : numDerangements n = a^2)
    (hn : n%37 = 26) : n%1369 = 433 := by
  have h := checkedSquareRow_sound 1369 sq1369 row1369 n a (by decide) (by decide +kernel) he hs
  have e : ∀ x : Fin 1369, x.val%37 = 26 → row1369.testBit x.val = true → x.val = 433 :=
    by decide +kernel
  exact e ⟨_,Nat.mod_lt n (by decide)⟩ (by change n%1369%37 = 26; rwa [Nat.mod_mod_of_dvd n
    (by decide : 37 ∣ 1369)]) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem sound1369 : Sound 666 f1369 :=
  checked 666 ⟨1369,4,666,545,104,666,0x36b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddbdf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7d,sq1369,row1369⟩ 371 79 (by decide +kernel)

theorem pass1369 (i j k l : ℕ) (hc : Candidate i j k l) :
    f1369.test i j k l = true := by
  have h := sound1369 i j k l hc
  unfold Filter.test at h
  rw [reduceDot 666 _ _ _ _ _ _ _ _ _ (by decide : f1369.d ∣ 666)] at h
  exact h

def case1369 (i j k l : ℕ) := (545*i+104*j+371*k+79*l)%18 = 10

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem project1369 (i j k l : ℕ) (hc : Candidate i j k l) (hp : case1369 i j k l) :
    (545*i+104*j+371*k+79*l)%666 = 316 := by
  let x := 545*i+104*j+371*k+79*l
  have h : ∀ v : Fin 666, v.val%18 = 10 → (0x36b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddbdf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7ddadf76b7d:ℕ).testBit v.val = true → v.val = 316 :=
    by decide +kernel
  apply h ⟨x%666,Nat.mod_lt _ (by decide)⟩
  · change x%666%18 = 10
    rw [Nat.mod_mod_of_dvd x (by decide : 18 ∣ 666)]
    exact hp
  · exact pass1369 i j k l hc

end A000166.Quad.R18
