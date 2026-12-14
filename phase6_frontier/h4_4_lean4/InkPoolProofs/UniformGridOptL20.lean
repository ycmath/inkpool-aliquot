import InkPoolProofs.SteinerGrid13_14
import InkPoolProofs.SteinerGrid7
import InkPoolProofs.SteinerGrid8
import InkPoolProofs.SteinerGrid9
import InkPoolProofs.SteinerGrid10
import InkPoolProofs.SteinerGrid11
import InkPoolProofs.SteinerGrid12

/-!
  UniformGridOptL20.lean
  Top-level pure-`decide` global optimality certificate for uniform interleaved TCitH
  parameter search across all `L = tau * 2^K <= 2^20`, `tau >= 1`, `K >= 1`, `wGrind <= 25`:
  - `sigBytesTCitH w tau tOpen >= 2142` for all `w >= 21` (`w = 21` optimal at `tau = 7, K = 17, T = 100`)
  - `sigBytesTCitH w tau tOpen >= 2107` for all `w >= 16` (`w = 16` optimal at `tau = 7, K = 17, T = 100`)
  - Positive constructive witness `interleavedAdmissible 7 17 100` achieving exact equality.
-/

namespace InkPoolProofs.UniformGridOptL20

open InkPoolProofs.TheoremP5_5A1
open InkPoolProofs.SteinerInterleaved
open InkPoolProofs.SteinerGrid13_14
open InkPoolProofs.SteinerGrid7
open InkPoolProofs.SteinerGrid8
open InkPoolProofs.SteinerGrid9
open InkPoolProofs.SteinerGrid10
open InkPoolProofs.SteinerGrid11
open InkPoolProofs.SteinerGrid12

theorem uniform_grid_opt_L20_w21 (tau K tOpen w : Nat)
    (h : interleavedAdmissible tau K tOpen) (hw : 21 ≤ w) :
    2142 ≤ sigBytesTCitH w tau tOpen := by
  by_cases h6 : tau ≤ 6
  · exact False.elim (layer0_low_tau tau K tOpen h6 h)
  · by_cases h7 : tau = 7
    · subst h7; exact (layer3c_tau7_floors h).1 w hw
    · by_cases h8 : tau = 8
      · subst h8; exact (layer3a_tau8_floors h).1 w hw
      · by_cases h9 : tau = 9
        · subst h9; exact (layer3b_tau9_floors h).1 w hw
        · by_cases h10 : tau = 10
          · subst h10; exact (layer2_tau10_floors h).1 w hw
          · by_cases h11 : tau = 11
            · subst h11; exact (layer2_tau11_floors h).1 w hw
            · by_cases h12 : tau = 12
              · subst h12; exact (layer2_tau12_floors h).1 w hw
              · by_cases h13 : tau = 13
                · subst h13; exact (layer1b_tau13_floors h).1 w hw
                · by_cases h36 : tau ≤ 36
                  · exact (layer1a_mid_tau_floors h).1 (by omega) h36 w hw
                  · exact (layer0_high_tau w tau tOpen).1 (by omega) hw

theorem uniform_grid_opt_L20_w16 (tau K tOpen w : Nat)
    (h : interleavedAdmissible tau K tOpen) (hw : 16 ≤ w) :
    2107 ≤ sigBytesTCitH w tau tOpen := by
  by_cases h6 : tau ≤ 6
  · exact False.elim (layer0_low_tau tau K tOpen h6 h)
  · by_cases h7 : tau = 7
    · subst h7; exact (layer3c_tau7_floors h).2 w hw
    · by_cases h8 : tau = 8
      · subst h8; exact (layer3a_tau8_floors h).2 w hw
      · by_cases h9 : tau = 9
        · subst h9; exact (layer3b_tau9_floors h).2 w hw
        · by_cases h10 : tau = 10
          · subst h10; exact (layer2_tau10_floors h).2 w hw
          · by_cases h11 : tau = 11
            · subst h11; exact (layer2_tau11_floors h).2 w hw
            · by_cases h12 : tau = 12
              · subst h12; exact (layer2_tau12_floors h).2 w hw
              · by_cases h13 : tau = 13
                · subst h13; exact (layer1b_tau13_floors h).2 w hw
                · by_cases h14 : tau = 14
                  · subst h14; exact layer1b_tau14_w16_floor h w hw
                  · by_cases h36 : tau ≤ 36
                    · exact (layer1a_mid_tau_floors h).2 (by omega) h36 w hw
                    · exact (layer0_high_tau w tau tOpen).2 (by omega) hw

theorem uniform_grid_opt_L20_witness :
    interleavedAdmissible 7 17 100 ∧
    sigBytesTCitH 21 7 100 = 2142 ∧
    sigBytesTCitH 16 7 100 = 2107 :=
  ⟨witness_tau7_K17, rfl, rfl⟩

theorem uniform_grid_opt_L20_verified :
    (∀ tau K tOpen w, interleavedAdmissible tau K tOpen → 21 ≤ w →
      2142 ≤ sigBytesTCitH w tau tOpen) ∧
    (∀ tau K tOpen w, interleavedAdmissible tau K tOpen → 16 ≤ w →
      2107 ≤ sigBytesTCitH w tau tOpen) ∧
    (interleavedAdmissible 7 17 100 ∧
      sigBytesTCitH 21 7 100 = 2142 ∧
      sigBytesTCitH 16 7 100 = 2107) :=
  ⟨uniform_grid_opt_L20_w21, uniform_grid_opt_L20_w16, uniform_grid_opt_L20_witness⟩

end InkPoolProofs.UniformGridOptL20
