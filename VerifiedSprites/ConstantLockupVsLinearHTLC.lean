import Mathlib.Tactic.Linarith

namespace VerifiedSprites.ConstantLockupVsLinearHTLC

/-- Sprites worst-case collateral lockup: two dispute rounds, independent of hop count. -/
def spritesLockup (delta : ℕ) : ℕ :=
  2 * delta

/-- Lightning HTLC cascading lockup on an `L`-hop path: one extra timeout per hop, plus the final claim. -/
def htlcLockup (L delta : ℕ) : ℕ :=
  (L + 1) * delta

/-- For two or more hops, Sprites freezes collateral strictly less than a cascading HTLC. -/
theorem sprites_beats_htlc_for_two_or_more_hops (L delta : ℕ) (hL : 2 ≤ L) (hδ : 1 ≤ delta) :
    spritesLockup delta < htlcLockup L delta := by
  unfold spritesLockup htlcLockup
  nlinarith

/-- Sprites lockup is the same on a 2-hop path and a 20-hop path. -/
theorem sprites_independent_of_hop_count (delta : ℕ) :
    (fun (_L : ℕ) => spritesLockup delta) 2 = (fun (_L : ℕ) => spritesLockup delta) 20 :=
  rfl

/-- Collateral-time product (lockup blocks times value) is strictly smaller under Sprites. -/
theorem collateral_time_product_saving (L delta v : ℕ) (hL : 2 ≤ L) (hδ : 1 ≤ delta) (hv : 1 ≤ v) :
    spritesLockup delta * v < htlcLockup L delta * v := by
  unfold spritesLockup htlcLockup
  have hlt : 2 * delta < (L + 1) * delta := by nlinarith
  exact Nat.mul_lt_mul_of_pos_right hlt (lt_of_lt_of_le (by decide) hv)

/-- Ten-hop path, Bitcoin-style `delta = 144`: 288 blocks versus 1,584 blocks. -/
theorem concrete_10_hop_lockup_reduction : spritesLockup 144 < htlcLockup 10 144 := by
  decide

/-- HTLC lockup grows strictly as the hop count grows, for a positive timeout. -/
theorem htlc_grows_strictly_with_hops (L1 L2 delta : ℕ) (hL : L1 < L2) (hδ : 1 ≤ delta) :
    htlcLockup L1 delta < htlcLockup L2 delta := by
  unfold htlcLockup
  nlinarith

end VerifiedSprites.ConstantLockupVsLinearHTLC
