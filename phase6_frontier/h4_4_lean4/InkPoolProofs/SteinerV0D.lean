import InkPoolProofs.SteinerFPDefs

namespace InkPoolProofs.SteinerV0D

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs
open InkPoolProofs.SteinerFPDefs

def mulPow5 : Nat → Nat → Nat
  | 0 => fun acc => acc
  | t + 1 => fun acc => mulPow5 t (Nat.mul acc 5)

def fastFPWalkStep (m ovh floorB w : Nat) (isTcith : Bool) : Bool :=
  if Nat.ble floorB (Nat.add 52 (Nat.mul m ovh)) then true
  else
    let tmax := Nat.div (Nat.sub (Nat.sub (Nat.sub floorB 1) 52) (Nat.mul m ovh)) 16
    let req := Nat.mul (if isTcith then 1 <<< m else 2) (1 <<< 103)
    let lhs := mulPow5 tmax w
    let rhs := Nat.mul (Nat.mul req pow2_80) (1 <<< tmax)
    Nat.ble (Nat.add lhs 1) rhs

def fastFPWalk (ovh floorB : Nat) (isTcith : Bool) : Nat → List Nat → Nat → Bool
  | 0 => fun _ _ => true
  | cnt + 1 => fun ws m =>
      match ws with
      | [] => false
      | w :: ws' =>
          fastFPWalkStep m ovh floorB w isTcith && fastFPWalk ovh floorB isTcith cnt ws' (Nat.add m 1)

def dropN : Nat → List Nat → List Nat
  | 0 => fun ws => ws
  | k + 1 => fun ws =>
      match ws with
      | [] => []
      | _ :: ws' => dropN k ws'

def drop12 (W : List Nat) : List Nat := dropN 12 W

def fastAllFP20W (W : FPTbl) : Bool :=
  let w13 := drop12 W
  fastFPWalk 49 1820 true 24 w13 13 &&
  fastFPWalk 64 1828 false 24 w13 13 &&
  fastFPWalk 65 1948 true 24 w13 13 &&
  fastFPWalk 80 1956 false 24 w13 13 &&
  fastFPWalk 70 1988 true 24 w13 13 &&
  fastFPWalk 85 1991 false 24 w13 13

def fastAllFP30W (W : FPTbl) : Bool :=
  let w13 := drop12 W
  fastFPWalk 49 1786 true 24 w13 13 &&
  fastFPWalk 64 1796 false 24 w13 13 &&
  fastFPWalk 65 1881 true 24 w13 13 &&
  fastFPWalk 80 1892 false 24 w13 13 &&
  fastFPWalk 70 1906 true 24 w13 13 &&
  fastFPWalk 85 1917 false 24 w13 13

def walkFPList (chk : FPTbl → Bool) : List FPTbl → Bool
  | [] => true
  | w :: ws => chk w && walkFPList chk ws

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem v0d_fp_tables_and_floors :
    checkFPRangeS certFPAll = true ∧
    natListEqS (fpMaxTblS certFP_0 certFP_1) certFU_0 = true ∧
    checkFURangeS certFPAll certFUAll = true ∧
    checkFPLengths36 certFPAll = true ∧
    checkFPLengths36 certFUAll = true ∧
    walkFPList fastAllFP20W [certFU_0, certFU_1, certFU_2, certFU_3, certFU_4, certFU_5, certFU_6, certFU_7, certFU_8, certFU_9,
                             certFU_10, certFU_11, certFU_12, certFU_13, certFU_14, certFU_15, certFU_16, certFU_17, certFU_18, certFU_19] = true ∧
    walkFPList fastAllFP30W certFUAll = true := by
  decide

end InkPoolProofs.SteinerV0D
