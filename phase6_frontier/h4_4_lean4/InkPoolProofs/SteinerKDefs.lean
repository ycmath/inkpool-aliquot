/-
  InkPool / Aliquot Phase 6 — Track H4.4 Formal Verification
  Module: InkPoolProofs.SteinerKDefs

  Pure computational checkers for Kronecker-packed (`B = 2^288`) exact Steiner-cover DP
  polynomials (`1 ≤ τ ≤ 12`), fixed-point `2^80` Chernoff envelopes at `z = 2/5` (`1 ≤ τ ≤ 36`),
  and all 12 universal signature floor specifications (`L ≤ 2^20` and `L ≤ 2^30`).
-/

import InkPoolProofs.SteinerCertData

namespace InkPoolProofs.SteinerKDefs

open InkPoolProofs.SteinerCertData

def kBase : Nat := 1 <<< 288
def limbBound : Nat := 1 <<< 128
def pow2_80 : Nat := 1 <<< 80
def cmaxOf (m : Nat) : Nat := (1914 - 49 * m) / 16

def coeff : Poly → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, c + 1 => coeff xs c

def tblRowAt : PolyTbl → Nat → Poly
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => tblRowAt rs i

def polyPrefixSum : Nat → Poly → Nat
  | 0, xs => coeff xs 0
  | t + 1, xs => polyPrefixSum t xs + coeff xs (t + 1)

def getTblAt : List PolyTbl → Nat → PolyTbl
  | [], _ => []
  | x :: _, 0 => x
  | _ :: rest, h + 1 => getTblAt rest h

def kLimb (p : Nat) : Nat → Nat
  | 0 => p % kBase
  | c + 1 => kLimb (p / kBase) c

def packPoly : Poly → Nat
  | [] => 0
  | x :: xs => Nat.add x ((packPoly xs) <<< 288)

def packTbl : PolyTbl → List Nat
  | [] => []
  | r :: rs => packPoly r :: packTbl rs

def checkBoundedPoly : Poly → Bool
  | [] => true
  | x :: xs => Nat.ble (x + 1) limbBound && checkBoundedPoly xs

def checkBoundedRows : PolyTbl → Bool
  | [] => true
  | r :: rs => Nat.ble r.length 117 && checkBoundedPoly r && checkBoundedRows rs

def checkBoundedTbl (tbl : PolyTbl) : Bool :=
  Nat.beq tbl.length 12 && checkBoundedRows tbl

def checkBoundedList : List PolyTbl → Bool
  | [] => true
  | t :: ts => checkBoundedTbl t && checkBoundedList ts

def kSumConv : List Nat → List Nat → Nat
  | [] => fun _ => 0
  | a :: as_ => fun bs =>
      match bs with
      | [] => 0
      | b :: bs' => Nat.add (Nat.mul a b) (kSumConv as_ bs')

def checkPackedLePoly : Nat → Nat → Poly → Bool
  | 0 => fun _ _ => true
  | cap + 1 => fun x ys =>
      match ys with
      | [] => Nat.ble (x % kBase) 0 && checkPackedLePoly cap (x / kBase) []
      | y :: ys' => Nat.ble (x % kBase) y && checkPackedLePoly cap (x / kBase) ys'

def kCheckCombLeSimpleAux (bFull : List Nat) : List Nat → Nat → List Nat → List Nat → PolyTbl → Bool
  | [] => fun _ _ _ uRest => uRest.isEmpty
  | am :: as_ => fun m bRest aRevPref uRest =>
      match bRest, uRest with
      | bm :: bs, um :: us =>
          let cap := cmaxOf m + 1
          let lin := Nat.add (am <<< 288) (bm <<< 288)
          let quad := kSumConv aRevPref bFull
          checkPackedLePoly cap (Nat.add lin quad) um &&
            kCheckCombLeSimpleAux bFull as_ (m + 1) bs (am :: aRevPref) us
      | _, _ => false

def kCheckCombLeSimple (A B U : PolyTbl) : Bool :=
  let pa := packTbl A
  let pb := packTbl B
  kCheckCombLeSimpleAux pb pa 1 pb [] U

def checkPolyLe : Poly → Poly → Bool
  | [] => fun _ => true
  | x :: xs => fun ys =>
      match ys with
      | [] => Nat.ble x 0 && checkPolyLe xs []
      | y :: ys' => Nat.ble x y && checkPolyLe xs ys'

def checkTblLe : PolyTbl → PolyTbl → Bool
  | [] => fun _ => true
  | r1 :: rs1 => fun ys =>
      match ys with
      | [] => false
      | r2 :: rs2 => checkPolyLe r1 r2 && checkTblLe rs1 rs2

def checkPSteps : List PolyTbl → Bool
  | [] => true
  | [_] => true
  | p0 :: p1 :: ps => kCheckCombLeSimple p0 p0 p1 && checkPSteps (p1 :: ps)

def checkUSteps : List PolyTbl → List PolyTbl → Bool
  | p0 :: p1 :: ps => fun us =>
      match us with
      | u0 :: u1 :: us' =>
          kCheckCombLeSimple u0 p0 u1 && kCheckCombLeSimple u0 p1 u1 && checkUSteps (p1 :: ps) (u1 :: us')
      | _ => true
  | _ => fun _ => true

def checkDyadic9
    (u_h0 u_h1 u_h2 p_h0 p_h1 p_h2 p_h3
     d_hm1_0 d_hm2_0 d_hm2_1 d_hm1_2 d_hm1_3
     leaf0 leaf1 leaf2 leaf3 : PolyTbl) : Bool :=
  checkBoundedList [d_hm1_0, d_hm2_0, d_hm2_1, d_hm1_2, d_hm1_3, leaf0, leaf1, leaf2, leaf3] &&
  kCheckCombLeSimple u_h1 p_h1 d_hm1_0 &&
  kCheckCombLeSimple u_h0 p_h0 d_hm2_0 &&
  kCheckCombLeSimple u_h0 p_h1 d_hm2_1 &&
  kCheckCombLeSimple d_hm2_0 p_h2 d_hm1_2 &&
  kCheckCombLeSimple d_hm2_1 p_h2 d_hm1_3 &&
  kCheckCombLeSimple u_h2 p_h2 leaf0 &&
  kCheckCombLeSimple d_hm1_0 p_h3 leaf1 &&
  kCheckCombLeSimple d_hm1_2 p_h3 leaf2 &&
  kCheckCombLeSimple d_hm1_3 p_h3 leaf3

/-! ### Fixed-Point `2^80` Generating Function Checkers (`z = 2/5`, `1 ≤ τ ≤ 36`) -/

def fpDot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + fpDot xs ys

def fpCombAux (bFull aRest bRest aRevPref : List Nat) : FPTbl :=
  match aRest, bRest with
  | am :: as_, bm :: bs =>
      let lin := (2 * (am + bm) + 4) / 5
      let sp := fpDot aRevPref bFull
      let quad := (sp + pow2_80 - 1) / pow2_80
      (lin + quad) :: fpCombAux bFull as_ bs (am :: aRevPref)
  | _, _ => []

def fpComb (A B : FPTbl) : FPTbl := fpCombAux B A B []

def fpMaxTbl : FPTbl → FPTbl → FPTbl
  | a :: as_, b :: bs => (if Nat.ble a b then b else a) :: fpMaxTbl as_ bs
  | _, _ => []

def fpGetAt : FPTbl → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => fpGetAt xs i

def getFPAt : List FPTbl → Nat → FPTbl
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, h + 1 => getFPAt xs h

def checkFPRange : List FPTbl → Bool
  | [] => true
  | [_] => true
  | f0 :: f1 :: fs => (fpComb f0 f0 == f1) && checkFPRange (f1 :: fs)

def checkFURange : List FPTbl → List FPTbl → Bool
  | p0 :: p1 :: ps, u0 :: u1 :: us =>
      (fpMaxTbl (fpComb u0 p0) (fpComb u0 p1) == u1) && checkFURange (p1 :: ps) (u1 :: us)
  | _, _ => true

def checkFPLengths36 : List FPTbl → Bool
  | [] => true
  | t :: ts => Nat.beq t.length 36 && checkFPLengths36 ts

/-! ### Universal Signature Floor Spec Checkers (`L ≤ 2^20` and `L ≤ 2^30`) -/

def checkPolySpecRow (m ovh floorB : Nat) (isTcith : Bool) (row : Poly) : Bool :=
  if Nat.ble floorB (52 + m * ovh) then true
  else
    let tmax := (floorB - 1 - 52 - m * ovh) / 16
    let req := (if isTcith then 1 <<< m else 2) * (1 <<< 103)
    Nat.ble (polyPrefixSum tmax row + 1) req

def checkPolySpecTblAux (m ovh floorB : Nat) (isTcith : Bool) : PolyTbl → Bool
  | [] => true
  | r :: rs => checkPolySpecRow m ovh floorB isTcith r && checkPolySpecTblAux (m + 1) ovh floorB isTcith rs

def checkAllPoly20 (tbl : PolyTbl) : Bool :=
  checkPolySpecTblAux 1 49 1820 true tbl &&
  checkPolySpecTblAux 1 64 1828 false tbl &&
  checkPolySpecTblAux 1 65 1948 true tbl &&
  checkPolySpecTblAux 1 80 1956 false tbl &&
  checkPolySpecTblAux 1 70 1988 true tbl &&
  checkPolySpecTblAux 1 85 1991 false tbl

def checkAllPoly30 (tbl : PolyTbl) : Bool :=
  checkPolySpecTblAux 1 49 1786 true tbl &&
  checkPolySpecTblAux 1 64 1796 false tbl &&
  checkPolySpecTblAux 1 65 1881 true tbl &&
  checkPolySpecTblAux 1 80 1892 false tbl &&
  checkPolySpecTblAux 1 70 1906 true tbl &&
  checkPolySpecTblAux 1 85 1917 false tbl

def checkFPSpecM (m ovh floorB : Nat) (isTcith : Bool) (W : FPTbl) : Bool :=
  if Nat.ble floorB (52 + m * ovh) then true
  else
    let tmax := (floorB - 1 - 52 - m * ovh) / 16
    let req := (if isTcith then 1 <<< m else 2) * (1 <<< 103)
    let lhs := (5 ^ tmax) * fpGetAt W (m - 1)
    let rhs := req * pow2_80 * (1 <<< tmax)
    Nat.ble (lhs + 1) rhs

def checkFPSpecRange (ovh floorB : Nat) (isTcith : Bool) (W : FPTbl) : Nat → Nat → Bool
  | _, 0 => true
  | m, cnt + 1 => checkFPSpecM m ovh floorB isTcith W && checkFPSpecRange ovh floorB isTcith W (m + 1) cnt

def checkAllFP20 (W : FPTbl) : Bool :=
  checkFPSpecRange 49 1820 true W 13 24 &&
  checkFPSpecRange 64 1828 false W 13 24 &&
  checkFPSpecRange 65 1948 true W 13 24 &&
  checkFPSpecRange 80 1956 false W 13 24 &&
  checkFPSpecRange 70 1988 true W 13 24 &&
  checkFPSpecRange 85 1991 false W 13 24

def checkAllFP30 (W : FPTbl) : Bool :=
  checkFPSpecRange 49 1786 true W 13 24 &&
  checkFPSpecRange 64 1796 false W 13 24 &&
  checkFPSpecRange 65 1881 true W 13 24 &&
  checkFPSpecRange 80 1892 false W 13 24 &&
  checkFPSpecRange 70 1906 true W 13 24 &&
  checkFPSpecRange 85 1917 false W 13 24

def checkOctavesPoly : (PolyTbl → Bool) → Nat → Bool
  | _, 0 => true
  | chk, h + 1 => chk (getTblAt certUAll h) && checkOctavesPoly chk h

def checkOctavesFP : (FPTbl → Bool) → Nat → Bool
  | _, 0 => true
  | chk, h + 1 => chk (getFPAt certFUAll h) && checkOctavesFP chk h

end InkPoolProofs.SteinerKDefs
