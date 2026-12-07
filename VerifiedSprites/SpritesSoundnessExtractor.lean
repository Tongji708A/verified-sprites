import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

namespace VerifiedSprites.SpritesSoundnessExtractor

/-- Strict upstream deadline versus inclusive downstream deadline at the shared boundary block. -/
theorem boundary_block_strict_vs_le_drains_router (T v : ℤ) (hv : 0 < v) :
    ¬ (T < T) ∧ T ≤ T ∧
      (if T < T then v else 0) - (if T ≤ T then v else 0) = -v ∧ -v < 0 := by
  simp
  omega

/-- Upstream deadline `T1` expires before downstream deadline `T2`; reveal at `T2` pays only outbound. -/
theorem mismatched_deadlines_T1_lt_T2_drains_router (T1 T2 v : ℤ) (h : T1 < T2) (hv : 0 < v) :
    ¬ (T2 ≤ T1) ∧ T2 ≤ T2 ∧
      (if T2 ≤ T1 then v else 0) - (if T2 ≤ T2 then v else 0) = -v ∧ -v < 0 := by
  omega

/-- One shared publication bit makes both hops move the same amount, so the router nets zero. -/
theorem canonical_preimage_manager_eliminates_race (t_pub T v : ℤ) :
    let b := decide (t_pub ≤ T)
    (if b then v else 0) - (if b then v else 0) = 0 := by
  intro b
  cases b <;> ring

/-- Intermediate hop credits and debits of the same preimage payment cancel across three balances. -/
theorem l_hop_telescope_sum (b0 b1 b2 p : ℤ) :
    ((b0 - p) + (b1 + p - p) + (b2 + p)) = b0 + b1 + b2 := by
  ring

end VerifiedSprites.SpritesSoundnessExtractor
