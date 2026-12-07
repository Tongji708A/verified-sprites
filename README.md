# Verified Sprites Constant-Lockup State Channels in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-sprites/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-sprites/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Sprites and State Channels: Payment Networks that Go Faster than Lightning* by Andrew Miller, Iddo Bentov, Surya Bakshi, Ranjit Kumaresan, and Patrick McCorry (Financial Cryptography and Data Security 2019, LNCS 11598, pp. 508–526 / [arXiv:1702.05812](https://arxiv.org/abs/1702.05812)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Sprites** (23 machine-checked declarations across 4 modules, kernel trust level 0):

- **Global Preimage Synchronization (`GlobalPreimageManager.lean`)**: Proves that referencing one shared `PreimageManager` condition makes incoming credit `+v` and outgoing debit `-v` cancel (`+v - v = 0`) for every routing intermediary across both reveal and timeout!
- **Constant vs. Linear Collateral Lockup (`ConstantLockupVsLinearHTLC.lean`)**: Proves `spritesLockup Δ < htlcLockup L Δ` (`2 * Δ < (L + 1) * Δ` for `L ≥ 2`) and quantifies `(L - 1) * Δ * v` collateral-time savings!
- **Non-Blocking Rebalancing (`NonBlockingDepositWithdrawal.lean`)**: Proves on-chain deposit/withdrawal deltas commute with off-chain conditional payment settlements.
- **Boundary-Block Inequality Mismatch Race (`SpritesSoundnessExtractor.lean`)**: Exhibits an exact `-v` intermediary loss at block `t = T` if upstream checks strict `t < T` while downstream checks inclusive `t ≤ T`, and proves zero intermediary loss across all `t` under a uniform `PreimageManager` predicate!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Shared on-chain `PreimageManager(h, T)` synchronizing all `L` hops on a single boolean event `revealedAt ≤ T` | `router_zero_net_exposure_always`, `three_hop_chain_conservation`, `sender_debited_iff_receiver_credited`, `timely_reveal_settles_all_hops`, `late_reveal_cancels_all_hops`, `pmPublishedBefore_iff_timely`, `routerNet_eq_zero` | [`GlobalPreimageManager.lean`](VerifiedSprites/GlobalPreimageManager.lean) |
| Hop-independent `O(Δ)` worst-case collateral lockup in Sprites vs. `L · Δ` cascading lockup in Lightning HTLCs | `sprites_beats_htlc_for_two_or_more_hops`, `sprites_independent_of_hop_count`, `collateral_time_product_saving`, `concrete_10_hop_lockup_reduction`, `htlc_grows_strictly_with_hops` | [`ConstantLockupVsLinearHTLC.lean`](VerifiedSprites/ConstantLockupVsLinearHTLC.lean) |
| In-flight credit/withdrawal adjustment `bal' = bal + dep - wdr` preserving off-chain state-channel continuity | `credit_is_sum`, `withdrawable_eq`, `deposit_commutes_with_offchain_payment`, `withdrawal_respecting_reserve_nonneg`, `two_party_channel_capacity_update`, `zero_downtime_round_continuity`, `over_withdrawal_without_reserve_underflows` | [`NonBlockingDepositWithdrawal.lean`](VerifiedSprites/NonBlockingDepositWithdrawal.lean) |
| Strict-vs-inclusive deadline mismatch race (`t < T` vs `t ≤ T` at `t = T`) causing intermediary `-v` loss, plus uniform-predicate conservation | `boundary_block_strict_vs_le_drains_router`, `mismatched_deadlines_T1_lt_T2_drains_router`, `canonical_preimage_manager_eliminates_race`, `l_hop_telescope_sum` | [`SpritesSoundnessExtractor.lean`](VerifiedSprites/SpritesSoundnessExtractor.lean) |

Total machine-checked declarations audited: **23** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Intermediary Fund Loss at Boundary Block `t = T` Under Asymmetric `<` vs. `≤` Deadline Predicates ([`SpritesSoundnessExtractor.lean`](VerifiedSprites/SpritesSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If two adjacent channels reference the same expiry height `T` with inconsistent comparison operators (`t < T` upstream vs. `t ≤ T` downstream), a preimage published at exact block `t = T` settles downstream (`-v`) while expiring upstream (`0`), costing the honest router `-v`!
   - **Our Solution**: We construct this `t = T` boundary loss witness and prove zero net router exposure across every block height when all hops delegate to one canonical `PreimageManager` boolean.
2. **Channel Underflow During Concurrent Withdrawal + In-Flight Payment ([`NonBlockingDepositWithdrawal.lean`](VerifiedSprites/NonBlockingDepositWithdrawal.lean))**:
   - **Open Problem During Verification**: Allowing withdrawal `wdr` against total balance without reserving in-flight conditional payment `v_locked` causes negative post-settlement balance.
   - **Our Solution**: We prove post-settlement non-negativity whenever `wdr ≤ bal - v_locked`!

## Scope

This repository mechanizes global `PreimageManager` multi-hop atomicity, constant `O(Δ)` lockup bounds, non-blocking deposits/withdrawals, and boundary-block predicate safety of Sprites.

## Axiom Audit

[`VerifiedSprites/Audit/Axioms.lean`](VerifiedSprites/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSprites/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_sprites,
  author       = {Xu, Hao},
  title        = {{Verified Sprites}: A {Lean~4} Formalization of Global PreimageManager Atomic Settlement, $\mathcal{O}(\Delta)$ Hop-Independent Collateral Lockup, Non-Blocking Deposits, and Boundary-Block Race Safety},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-sprites}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Sprites and State Channels: Payment Networks that Go Faster than Lightning* by Andrew Miller, Iddo Bentov, Surya Bakshi, Ranjit Kumaresan, and Patrick McCorry (Financial Cryptography and Data Security 2019, LNCS 11598, pp. 508–526 / [arXiv:1702.05812](https://arxiv.org/abs/1702.05812)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
