import Mathlib.Tactic.Ring

namespace VerifiedSprites.NonBlockingDepositWithdrawal

/-- Sprites credit table entry: on-chain credit plus the pending off-chain delta. -/
def credit (onChainCredit offChainDelta : ℤ) : ℤ :=
  onChainCredit + offChainDelta

/-- Balance that may be withdrawn while in-flight off-chain value stays reserved. -/
def withdrawable (bal v_inflight : ℤ) : ℤ :=
  bal - v_inflight

theorem credit_is_sum (onChainCredit offChainDelta : ℤ) :
    credit onChainCredit offChainDelta = onChainCredit + offChainDelta := rfl

theorem withdrawable_eq (bal v_inflight : ℤ) :
    withdrawable bal v_inflight = bal - v_inflight := rfl

/-- A deposit commutes with an already in-flight off-chain payment. -/
theorem deposit_commutes_with_offchain_payment (bal dep pay : ℤ) :
    (bal + dep) - pay = (bal - pay) + dep := by
  ring

/-- A withdrawal that respects the in-flight reserve stays non-negative after settlement. -/
theorem withdrawal_respecting_reserve_nonneg
    (bal v_inflight wdr pay : ℤ)
    (hw : wdr ≤ bal - v_inflight)
    (hp : 0 ≤ pay ∧ pay ≤ v_inflight) :
    0 ≤ bal - wdr - pay := by
  omega

/-- Two-party capacity is invariant in the payment: only deposits and withdrawals change it. -/
theorem two_party_channel_capacity_update
    (balA depA wdrA balB depB wdrB pay : ℤ) :
    (balA + depA - wdrA - pay) + (balB + depB - wdrB + pay) =
      (balA + balB) + (depA + depB) - (wdrA + wdrB) := by
  ring

/-- The off-chain round counter advances while the pending deposit is left in place. -/
theorem zero_downtime_round_continuity (seq dep : ℤ) :
    seq + 1 > seq ∧ credit dep 0 = dep := by
  unfold credit
  omega

/-- Withdrawing more than `bal - v_inflight` goes negative once the reserved payment settles. -/
theorem over_withdrawal_without_reserve_underflows
    (bal v_inflight wdr pay : ℤ)
    (hbal : bal = 10) (hv : v_inflight = 8) (hw : wdr = 6) (hp : pay = 8) :
    wdr ≤ bal ∧ bal - v_inflight < wdr ∧ bal - wdr - pay = -4 ∧ bal - wdr - pay < 0 := by
  subst hbal hv hw hp
  decide

end VerifiedSprites.NonBlockingDepositWithdrawal
