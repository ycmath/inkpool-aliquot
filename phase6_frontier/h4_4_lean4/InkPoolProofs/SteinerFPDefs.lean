/-
  InkPool / Aliquot Phase 6 — Track H4.4 Formal Verification
  Module: InkPoolProofs.SteinerFPDefs

  Strictly 1-argument structural-recursion (`List.rec` / `Nat.rec`, ZERO `WellFounded.fix`)
  definitions for Fixed-Point `2^80` Chernoff envelopes (`z = 2/5`, `1 ≤ τ ≤ 36`) and
  O(n) floor / boundedness checkers used by `SteinerVerify0` and `TheoremP5_5A1`.
-/

import InkPoolProofs.SteinerKDefs

namespace InkPoolProofs.SteinerFPDefs

open InkPoolProofs.SteinerCertData
open InkPoolProofs.SteinerKDefs

def fpDotS : List Nat → List Nat → Nat
  | [] => fun _ => 0
  | x :: xs => fun ys =>
      match ys with
      | [] => 0
      | y :: ys' => Nat.add (Nat.mul x y) (fpDotS xs ys')

def fpCombAuxS (bFull : List Nat) : List Nat → List Nat → List Nat → FPTbl
  | [] => fun _ _ => []
  | am :: as_ => fun bRest aRevPref =>
      match bRest with
      | [] => []
      | bm :: bs =>
          let lin := Nat.div (Nat.add (Nat.mul 2 (Nat.add am bm)) 4) 5
          let sp := fpDotS aRevPref bFull
          let quad := Nat.div (Nat.sub (Nat.add sp pow2_80) 1) pow2_80
          Nat.add lin quad :: fpCombAuxS bFull as_ bs (am :: aRevPref)

def fpCombS (A B : FPTbl) : FPTbl := fpCombAuxS B A B []

def fpMaxTblS : FPTbl → FPTbl → FPTbl
  | [] => fun _ => []
  | a :: as_ => fun bs =>
      match bs with
      | [] => []
      | b :: bs' => (if Nat.ble a b then b else a) :: fpMaxTblS as_ bs'

def natListEqS : List Nat → List Nat → Bool
  | [] => fun ys => ys.isEmpty
  | x :: xs => fun ys =>
      match ys with
      | [] => false
      | y :: ys' => Nat.beq x y && natListEqS xs ys'

def checkFPRangeS : List FPTbl → Bool
  | [] => true
  | [_] => true
  | f0 :: f1 :: fs => natListEqS (fpCombS f0 f0) f1 && checkFPRangeS (f1 :: fs)

def checkFURangeS : List FPTbl → List FPTbl → Bool
  | p0 :: p1 :: ps => fun us =>
      match us with
      | u0 :: u1 :: us' =>
          natListEqS (fpMaxTblS (fpCombS u0 p0) (fpCombS u0 p1)) u1 &&
            checkFURangeS (p1 :: ps) (u1 :: us')
      | _ => true
  | _ => fun _ => true

/-- 1-pass linear prefix sum `∑_{c = 0}^{t} coeff xs c` (`Nat.rec`, zero `WellFounded.fix`). -/
def polyPrefixSumS : Nat → Poly → Nat
  | 0 => fun xs =>
      match xs with
      | [] => 0
      | x :: _ => x
  | t + 1 => fun xs =>
      match xs with
      | [] => 0
      | x :: xs' => Nat.add x (polyPrefixSumS t xs')

def checkPolySpecRowS (m ovh floorB : Nat) (isTcith : Bool) (row : Poly) : Bool :=
  if Nat.ble floorB (Nat.add 52 (Nat.mul m ovh)) then true
  else
    let tmax := Nat.div (Nat.sub (Nat.sub (Nat.sub floorB 1) 52) (Nat.mul m ovh)) 16
    let req := Nat.mul (if isTcith then 1 <<< m else 2) (1 <<< 103)
    Nat.ble (Nat.add (polyPrefixSumS tmax row) 1) req

def checkPolySpecTblAuxS (ovh floorB : Nat) (isTcith : Bool) : PolyTbl → Nat → Bool
  | [] => fun _ => true
  | r :: rs => fun m => checkPolySpecRowS m ovh floorB isTcith r && checkPolySpecTblAuxS ovh floorB isTcith rs (Nat.add m 1)

def checkAllPoly20S (tbl : PolyTbl) : Bool :=
  checkPolySpecTblAuxS 49 1820 true tbl 1 &&
  checkPolySpecTblAuxS 64 1828 false tbl 1 &&
  checkPolySpecTblAuxS 65 1948 true tbl 1 &&
  checkPolySpecTblAuxS 80 1956 false tbl 1 &&
  checkPolySpecTblAuxS 70 1988 true tbl 1 &&
  checkPolySpecTblAuxS 85 1991 false tbl 1

def checkAllPoly30S (tbl : PolyTbl) : Bool :=
  checkPolySpecTblAuxS 49 1786 true tbl 1 &&
  checkPolySpecTblAuxS 64 1796 false tbl 1 &&
  checkPolySpecTblAuxS 65 1881 true tbl 1 &&
  checkPolySpecTblAuxS 80 1892 false tbl 1 &&
  checkPolySpecTblAuxS 70 1906 true tbl 1 &&
  checkPolySpecTblAuxS 85 1917 false tbl 1

def checkOctavesPolyS (chk : PolyTbl → Bool) : Nat → Bool
  | 0 => true
  | h + 1 => chk (getTblAt certUAll h) && checkOctavesPolyS chk h

/-- Precomputed `5^0 .. 5^k` list (`Nat.rec`). -/
def buildPow5S : Nat → Nat → List Nat
  | 0 => fun cur => [cur]
  | k + 1 => fun cur => cur :: buildPow5S k (Nat.mul cur 5)

def pow5Table120 : List Nat := buildPow5S 120 1

def checkFPSpecMS (m ovh floorB : Nat) (isTcith : Bool) (W : FPTbl) : Bool :=
  if Nat.ble floorB (Nat.add 52 (Nat.mul m ovh)) then true
  else
    let tmax := Nat.div (Nat.sub (Nat.sub (Nat.sub floorB 1) 52) (Nat.mul m ovh)) 16
    let req := Nat.mul (if isTcith then 1 <<< m else 2) (1 <<< 103)
    let lhs := Nat.mul (fpGetAt pow5Table120 tmax) (fpGetAt W (Nat.sub m 1))
    let rhs := Nat.mul (Nat.mul req pow2_80) (1 <<< tmax)
    Nat.ble (Nat.add lhs 1) rhs

def checkFPSpecRangeS (ovh floorB : Nat) (isTcith : Bool) (W : FPTbl) : Nat → Nat → Bool
  | 0 => fun _ => true
  | cnt + 1 => fun m => checkFPSpecMS m ovh floorB isTcith W && checkFPSpecRangeS ovh floorB isTcith W cnt (Nat.add m 1)

def checkAllFP20S (W : FPTbl) : Bool :=
  checkFPSpecRangeS 49 1820 true W 24 13 &&
  checkFPSpecRangeS 64 1828 false W 24 13 &&
  checkFPSpecRangeS 65 1948 true W 24 13 &&
  checkFPSpecRangeS 80 1956 false W 24 13 &&
  checkFPSpecRangeS 70 1988 true W 24 13 &&
  checkFPSpecRangeS 85 1991 false W 24 13

def checkAllFP30S (W : FPTbl) : Bool :=
  checkFPSpecRangeS 49 1786 true W 24 13 &&
  checkFPSpecRangeS 64 1796 false W 24 13 &&
  checkFPSpecRangeS 65 1881 true W 24 13 &&
  checkFPSpecRangeS 80 1892 false W 24 13 &&
  checkFPSpecRangeS 70 1906 true W 24 13 &&
  checkFPSpecRangeS 85 1917 false W 24 13

def checkOctavesFPS (chk : FPTbl → Bool) : Nat → Bool
  | 0 => true
  | h + 1 => chk (getFPAt certFUAll h) && checkOctavesFPS chk h

end InkPoolProofs.SteinerFPDefs
