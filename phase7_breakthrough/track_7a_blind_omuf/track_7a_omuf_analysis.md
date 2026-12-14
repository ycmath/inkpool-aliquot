# Track 7A — Feasibility Audit of `ZeroGrind-128` in the $\mathcal{F}_{\text{Prep}}$-Hybrid & Route A vs. Route B Architectural Selection

> **Scope & Graveyard Compliance:** This document audits the current `InkPool-Blind-2PC-ZeroGrind-128` schedule implemented in [`blind_2pc_proto.py`](../../phase6_frontier/h3_1_blind_2pc/blind_2pc_proto.py) and rigorously compares candidate concurrent-OMUF proof architectures. Every analysis step preserves the 10-step Itoh–Tsujii Frobenius–Beaver chain (`Lemma 5.4` / `Lemma P6-H3.1-B`, **0** public $W = X \cdot \rho$ openings, **0** bits of $\mathbf{1}[X=0]$ leakage) and explicitly enforces non-recurrence of all four withdrawn Phase 6 OMUF proof defects (`G1`–`G4` in [`blind_2pc_theory.md`](../../phase6_frontier/h3_1_blind_2pc/blind_2pc_theory.md) §5.2 and [`05_privacy.tex`](../../phase5_horizon/publication/sections/05_privacy.tex) §5.3).

---

## 1. Exact Message Schedule & Manifest Audit of Current `ZeroGrind-128`

In [`blind_2pc_proto.py`](../../phase6_frontier/h3_1_blind_2pc/blind_2pc_proto.py), `InkPool-Blind-2PC-ZeroGrind-128` instantiates `Sign-RT` (`InkPoolRainTreeSign`) with parameters $(m, n) = (168, 168)$, $\tau = 12$, $K = [11^9, 10^3]$, $L = 21{,}504$ leaves, $B_{\text{chal}} = 129$, $t_{\text{open}} = 129$, $w_{\text{grind}} = 0$, $p_{\text{open}} = 1.0$, $\ell_{\text{vole}} = 568$ bits ($71\text{ B}$), and output signature length $|\sigma| = 3{,}348\text{ B}$ (`PK = 53 B`).

### 1.1 Offline $\mathcal{F}_{\text{Prep}}$ Correlation Manifest

`build_session_prep_manifest(INKPOOL_BLIND_2PC_ZEROGRIND_128)` allocates single-use authenticated shares under an ephemeral per-session MAC key $\Delta = \Delta_S \oplus \Delta_U \in \mathbb{F}_{2^{128}}^\times$ (`SVOLECorrelationDealer`, lines 2369–2520) across the following exact counts:

| Manifest Entry | Count | Exact Breakdown |
| :--- | ---: | :--- |
| Signer input masks (`S`) | `635` lanes | `168` ($x_{\text{mq}}$) + `128` ($\mathsf{salt}_S$) + `128` ($\mathsf{seed}_S$) + `211` ($s_{\text{lock}}$) |
| User input masks (`U`) | `723` lanes | `128` ($\mathsf{salt}_U$) + `128` ($\mathsf{seed}_U$) + `256` ($\mu$) + `211` ($r_{\text{pad},U}$) |
| Itoh–Tsujii Frobenius–Beaver tuples | `7,550,760` tuples | `755,076` S-boxes (`752,652` pre-$\mu$ + `2,424` post-$\mu$) $\times 10$ steps |
| Standard $\mathbb{F}_{2^{128}}$ Beaver triples | `181,770` triples | Bool (`936`) + ActivePK (`334`) + `Hchk` (`1,040`) + `QS` (`71,988`) + `Demux`/`Mux` (`107,472`) |
| Total $\mathbb{F}_{2^{128}}$ multiplications | `7,732,530` triples | `7,550,760 + 181,770` |
| $\mathbb{F}_2$-linear op pairs $([R], [M(R)])$ | `776,716` in/out lanes | `603,244` of $128 \times 128$ + `21,684` blocks of $1024 \times 1024$ (`173,472` lanes) |
| Bit-unpack correlations $([R], [r_{\text{bits}}])$ | `709` lanes | `707` (`SummaryUnpack`) + `2` (`C2Unpack`) |

### 1.2 Exact 20-Stage Online Wire Schedule (`Blind2PCProtocolRunner.execute`, `w_grind == 0`)

Tracing lines 3181–3809 and `dual_locked_release_to_user` (lines 3133–3179) of [`blind_2pc_proto.py`](../../phase6_frontier/h3_1_blind_2pc/blind_2pc_proto.py) yields the exact online protocol schedule (`1,029` wire rounds, `278,160,912` bidirectional bytes):

| Stage | Phase Label (`WireChannel`) | Direction | Payload / Algebraic Action |
| :---: | :--- | :---: | :--- |
| 0 | `Blind2PCProtocolRunner.__init__` | Local | Constant-time equality check of pre-agreed `pk_s`; `WireChannel` uses static prefix `InkPool-H31-WireTranscript\|` |
| 1 | `Input\|S` | `S -> U` | `d_S = (x_mq \|\| salt_S \|\| seed_S) ^ r_S_in` (`424` lanes = `6,784 B`) |
| 2 | `Input\|U` | `U -> S` | `d_U = (salt_U \|\| seed_U \|\| mu) ^ r_U_in` (`512` lanes = `8,192 B`) |
| 3 | `Check\|Bool` | `S <-> U` | `936` Beaver openings verifying $b(b \oplus 1) = 0$ (zero-constraint recorded) |
| 4 | `Check\|ActivePK` | `S <-> U` | `334` Beaver openings verifying $F_{\text{MQ2}}([x_{\text{mq}}]) \oplus y_{\text{mq}} = 0$ (zero-constraint) |
| 5 | `SaltRC\|R0..R2` | `S <-> U` | `3` linear openings computing $\mathsf{rc}_r([\mathsf{salt}])$ |
| 6 | `TreeRoot`, `Tree\|L0..L10` | `S <-> U` | Disjoint GGM `Rain-128` tree expansion (`21,492` nodes $\times 3$ rounds $\times 10$ OTPs + `M_r`) |
| 7 | `Leaves`, `LeafTrunc` | `S <-> U` | `150,528` leaf `Rain-128` expansions (`21,504` $\times 7$ lanes) + `21,504` last-lane truncations |
| 8 | `Hcom` | `S <-> U` | 4-ary `RainJive-1024` Merkle tree over `21,504` leaf commitments |
| 9 | `SummaryUnpack` | `S <-> U` | Bit-unpack of `707` summary lanes (`u_rounds`, `v_cols`, `h_com`) |
| 10 | `Ch1` | `S <-> U` | 4-ary `RainJive-1024` tree hash of `(tr, mu, salt, h_com, d_0, c_corrs)` |
| 11 | `H1RC`, `Ch1XOF` | `S <-> U` | `344` `Rain-128` expansions yielding `[chi_lo, chi_hi, eta0, eta1]` |
| 12 | `Hchk`, `HchkTrunc16` | `S <-> U` | `1,040` Beaver openings + `130` `trunc16` linear ops yielding `u_tilde, v_tilde` |
| 13 | `QS\|R1`, `QS\|R2` | `S <-> U` | `71,988` Karatsuba Beaver openings in $\mathbb{F}_{2^{256}}$ yielding `[a0], [a1]` |
| 14 | `Hv`, `Ch2` | `S <-> U` | `RainJive-1024` Merkle `Hv` and 1-block `Ch2` yielding `[c_2]` |
| 15 | `C2Unpack`, `Demux\|L2..L11`, `CoverMux` | `S <-> U` | Unpack `[c_2]`, `10` Demux rounds, and oblivious `CoverMux` yielding `final_out_w` (`211` lanes) |
| **16** | **`OutLockCom\|P2`** | **`S -> U`** | **`com_lock = SHAKE256("SPDZ-LockCom\|\x02" \|\| s_lock_bytes)` (`32 B`)** |
| **17** | **`OutLocked\|P2`** | **`S <-> U`** | **Open `z_hat = final_out_w ^ s_lock ^ r_pad_U` (`211 * 16 = 3,376 B` each way)** |
| **18** | **`MAC-CoinCom..MAC-ZeroOpen` (`Phase2`)** | **`S <-> U`** | **4-round commit-then-open batched SPDZ MAC & zero-constraint check** |
| **19** | **`OutUnlock\|P2`** | **`S -> U`** | **Signer transmits `s_lock` (`3,376 B`); User can now reconstruct $\sigma$!** |
| **20** | **`MAC-CoinCom..MAC-ZeroOpen` (`Unlock2`)** | **`S <-> U`** | **4-round post-unlock interactive SPDZ MAC check on `[s_lock] == s_lock_rx` (can still abort!)** |

---

## 2. Feasibility Verdict for Current `ZeroGrind-128`: Four Exact Structural Barriers

**Verdict:** Under the standard concurrent OMUF game (where a session that aborts in `Unlock2` is not counted as a completed Signer issuance, or where the simulator cannot rewrite $\mathcal{F}_{\text{Prep}}$ after `OutLocked|P2`), **no black-box single-ROM concurrent OMUF simulator can succeed on the exact unmodified `ZeroGrind-128` message schedule.** Specifically, four structural barriers block a clean proof:

### Barrier B1 — The Fatal SPDZ Intermediate-Wire Trap (Without $\mathcal{F}_{\text{Prep}}$ $\Delta$-Equivocation)
Suppose a simulator $\mathcal{S}$ treats $\mathcal{F}_{\text{Prep}}$ as an unforgeable ideal box (i.e., $\mathcal{S}$ does not know or cannot adjust against the global MAC key $\Delta = \Delta_S \oplus \Delta_U$, or uses a naive non-equivocating `BlindSignerParty` with dummy $x_{\text{dummy}} = 0$). By Stage 17 (`OutLocked|P2`), the User $\mathcal{A}$ has deterministically accumulated SPDZ share halves `(final_out_w.u.val, final_out_w.u.mac)` over all 7.73M multiplication gates and 776k linear layers, together with `(s_lock.u.val, s_lock.u.mac)`. Those shares algebraically lock the underlying field vector to the circuit output $O_{\text{dummy}}$ of $x_{\text{dummy}}$ (and `err_pk` to $F_{\text{MQ2}}(x_{\text{dummy}}) \oplus y_{\text{mq}} \neq 0$). Any attempt to substitute an external `Sign-RT` signature $\sigma^* \leftarrow \mathcal{O}_{\text{Prehash}}(\mu)$ at Stage 19 leaves a nonzero MAC residual $(\sigma^* \oplus O_{\text{dummy}}) \cdot \Delta \neq 0$ either on `err_pk` / `OutLocked|P2` in `Phase2` (Stage 18) or on `[s_lock]` in `Unlock2` (Stage 20), causing `SPDZProtocolAbortError` with probability $1 - 2^{-128}$. *(For the two-phase profiles `Turbo-128` and `OnlineOpt-128`, the trap is even starker: $c_2$ is unlocked in clear at Phase 1 before `nonce` is chosen in Phase 2, so $\sigma^*$ would have to collide with an already-revealed $c_2$.)*

### Barrier B2 — The Post-Release Abort-Capable `Unlock2` Trap (Even WITH $\mathcal{F}_{\text{Prep}}$ $\Delta$-Equivocation!)
Even when the simulator simulates $\mathcal{F}_{\text{Prep}}$, knows $\Delta = \Delta_S \oplus \Delta_U$, extracts $\mu$ straight-line at Stage 2 (`Input|U`), and adjusts `err_pk.s.mac` by $y_{\text{mq}} \cdot \Delta$ and `locked_w.s.mac` by $(Z_{\text{actual}} \oplus \hat{z}_{\text{rand}}) \cdot \Delta$, **the current `ZeroGrind-128` schedule STILL fails at Stages 19–20**:
- At Stage 19 (`OutUnlock|P2`), `BlindSignerParty` sends `s_lock` to $\mathcal{A}$. At that exact moment, $\mathcal{A}$ holds $\hat{z}$, $r_{\text{pad},U}$, and `s_lock`, and immediately recovers $\sigma^* = \hat{z} \oplus r_{\text{pad},U} \oplus s_{\text{lock}}$.
- Immediately afterward, Stage 20 (`Unlock2`) executes a 4-round interactive commit-then-open SPDZ MAC check in which **`BlindSignerParty` checks $\sigma_S \stackrel{?}{=} \sigma_U$ and raises `SPDZProtocolAbortError` if $\mathcal{A}$ withholds or corrupts its response** (`blind_2pc_proto.py:3176, 4848`).
- Consequently, a concurrent adversary $\mathcal{A}$ can open $\ell + 1$ sessions, pass `Phase2` in all $\ell + 1$ (forcing the simulator to query $\mathcal{O}_{\text{Prehash}}$ $\ell + 1$ times), extract $\ell + 1$ valid signatures from `OutUnlock|P2`, and then intentionally abort `Unlock2` in one or all sessions! Under standard OMUF completion accounting ($\le \ell$ non-aborted Signer completions), $\mathcal{A}$ obtains $\ell + 1$ signatures while triggering $\le \ell$ (even $0$) Signer-completed sessions, breaking the reduction (`G4`).

### Barrier B3 — `OutLockCom|P2` Pre-Oracle Commitment vs. Single Shared ROM
In Stage 16, `S` sends `com_lock = SHAKE256("SPDZ-LockCom|\x02" || s_lock)` *before* `OutLocked|P2` (Stage 17) and *before* `Phase2` (Stage 18). Because $\mathcal{O}_{\text{Prehash}}(\mu)$ cannot safely be queried until *after* `Phase2` passes, a simulator for the current schedule must commit a uniform 32-byte `com_lock` in Stage 16 and retroactively program the single shared ROM at `"SPDZ-LockCom|\x02" || s_lock_prog` in Stage 19, requiring an explicit min-entropy / collision bound ($Q_H \cdot 2^{-128}$ under `Sign-RT`'s 128-bit `salt16`) against adversarial pre-queries after Stage 17 reveals $\hat{z}$.

### Barrier B4 — `Input|S`-First Ordering & Unbound `WireChannel` Domain
Stage 1 (`Input|S`) transmits Signer input shares before Stage 2 (`Input|U`) commits User inputs, and `WireChannel` hashes messages starting from a fixed string `b"InkPool-H31-WireTranscript|"` without domain-binding `(param_tag, sid, pk_s)` into the `Phase2` Fiat–Shamir weights $\gamma$.

---

## 3. Route A vs. Route B Evaluation & Selection of `ZeroGrind-CF-128`

To eliminate Barriers B1–B4 while preserving `PK = 53 B`, `Sig = 3,348 B` (`49.69x` compression vs. Phase 5), `p_open = 1.0`, `w_grind = 0`, `DFR = 0`, `0` rings, `0` lattices, `0` trapdoors, and `0` public $W = X\rho$ openings, we evaluate the two candidate design routes:

### 3.1 Route A Variants (2PC Simulator + $\mathcal{F}_{\text{Prep}}$ $\Delta$-Control + Single-ROM Programming)
- **Route A-Direct (Direct-to-MQ-OW):** The simulator simulates $\mathcal{F}_{\text{Prep}}$ (learning $\Delta, r_{U,\text{in}}, r_{\text{pad},U}$), extracts $\mu$ straight-line at `Input|U`, evaluates the SPDZ circuit on $x_{\text{dummy}} = 0$ with $\Delta$-adjusted MAC offsets (`y_mq * Delta`, `shift_z * Delta`), waits for `Phase2` to pass, generates a simulated `Sign-RT` signature via **HVZK + single shared `Ch2` ROM programming** (without knowing $x_{\text{mq}}$), unlocks it at `OutUnlock|P2`, and then runs the **Bellare–Neven 2-Forking Lemma ONCE** at the end on the single unprogrammed forgery among the $\ell + 1$ outputs (`0` rewinding during the $\ell$ concurrent sessions!).
- **Route A-Modular (Two-Step `OMUF -> Prehash-EUF-CMA -> F_2-MQ OW`):** Identical 2PC simulator, except at `OutUnlock|P2` it queries an external `Prehash-EUF-CMA(Sign-RT)` oracle $\mathcal{O}_{\text{Prehash}}(\mu)$ (`loss_factor = 1`, **0** ROM programming and **0** rewinding in the concurrent OMUF reduction), and a separate single-instance Bellare–Neven 2-Fork reduction proves `Prehash-EUF-CMA(Sign-RT)` from $\mathbb{F}_2$-MQ One-Wayness + `Assumption 5.2`.

**Critical Check on `RainJive-1024` Inside SPDZ vs. `Assumption 5.2`:** Does evaluating `RainJive-1024` algebraically inside SPDZ conflict with modeling `RainJive-1024` as a ROM in `Prehash-EUF-CMA(Sign-RT)`? **No.** Every internal wire of `RainJive-1024` evaluated inside SPDZ on $x_{\text{dummy}} = 0$ is OTP-masked by $\mathcal{F}_{\text{Prep}}$ (`e_j = b_j ^ r_j`, `d = x ^ r`), and `OutLocked|P2` masks the dummy circuit output by `z_hat_rand`, which is immediately overridden by `s_lock_prog` at `OutUnlock|P2`. Thus the adversary **never** learns any evaluation of `RainJive-1024` on $x_{\text{dummy}}$—only the external signature $\sigma^*$.

### 3.2 Route B Candidates (Commit-First / KLR21 / Decoupled / Blinded-Tag)
- **Route B1 (`KLR21` Cut-and-Choose or PKE+NIZK Boost):** Applying `KLR21` cut-and-choose across $k = 40\text{–}128$ parallel sessions blows up `ZeroGrind-128`'s `278.16 MB` online traffic to `11.1–35.6 GB` per signature and `192 GB` preprocessing to `> 7.6 TB`; using `PKE + NIZK` over `m` inside the signature violates `Lemma H3-W` (`> 100 KB`, destroying `< 4 KB` size).
- **Route B2 (Non-2PC Blinded-Tag / Fischlin):** Strictly impossible below `8–102 KB` in a 0-ring, 0-lattice charter (`Lemmas H3-W` and `H3-K`).
- **Route B3 (Boolean Garbled Circuits `WRK17` to eliminate SPDZ MAC shares):** Evaluating `7.73M` $\mathbb{F}_{2^{128}}$ multiplications as Boolean AND gates (`~6,000` Karatsuba ANDs/mul $\times 32\text{ B}$) costs `~1.48 TB` per signature (`~5,300x` worse than SPDZ).
- **Route B4 (Commit-First `Input|U` + Designated-Verifier `sVOLE` Lock `DV-sVOLE-Lock`):** Committing `Input|U` at Round 0 (before `Input|S`) plus binding `(sid, pk_s)` into the SPDZ transcript and replacing `OutLockCom|P2` + `Unlock2` with a **1-move Designated-Verifier `sVOLE` Output Lock (`DV-sVOLE-Lock`)** eliminates Barriers B2, B3, and B4 simultaneously—with **zero extra online rounds** (in fact **saving 5 rounds**: `1,029 -> 1,024`) and **0.0023% wire delta** (`+6,432 B`).

### 3.3 Comparative Selection Matrix

| Architecture | Final Sig | Online Wire / Rounds | Prep (Ferret+SM) | Concurrent OMUF Proof | Bottleneck / Flaw |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Current `ZeroGrind-128` | `3,348 B` | `278.16 MB` / `1,029` | `192.01 GB` | **Fails (Barriers B1–B4)** | Post-release `Unlock2` abort trap + `OutLockCom` ROM |
| Route B1 (`KLR21` C&C, $k=40$) | `3,348 B` | `~11.1 GB` / `~1,031` | `~7.68 TB` | Proved (`40x` blowup) | Impractical `40x` bandwidth & prep |
| Route B3 (Boolean `WRK17` GC) | `3,348 B` | `~1.48 TB` / `~10` | `~1.48 TB` | Proved | `5,300x` wire blowup |
| **Selected: `ZeroGrind-CF-128`** *(Route A + Commit-First `Input\|U` + `DV-sVOLE-Lock`)* | **`3,348 B`** | **`278.17 MB` / `1,024`** | **`192.01 GB`** | **PROVED ($\mathcal{F}_{\text{Prep}}$-hybrid + single ROM, `loss = 1` to `Sign-RT`, 2-Fork to MQ-OW)** | **None (`0` post-release rounds, `0` ROM prog. in Step 1)** |

**Selection Verdict:** **`ZeroGrind-CF-128`** (integrating Commit-First `Input|U`-first ordering, `sid || pk_s`-bound transcripts, and `256`-bit `DV-sVOLE-Lock` into `ZeroGrind-128`'s SPDZ circuit, analyzed both modularly via `Prehash-EUF-CMA(Sign-RT)` and directly to `F_2-MQ OW + Assumption 5.2`) is the strictly strongest design, simultaneously closing all four barriers (`B1`–`B4`) while actually reducing online round count (`1,029 -> 1,024`) and preserving the `3,348 B` stateless output signature.
