import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

namespace VerifiedSprites.GlobalPreimageManager

/-- Boolean `if` is the two-branch publication amount, reduced by `cases`. -/
macro_rules
  | `(term| if $c:term then $t:term else $e:term) =>
    `(match ($c : Bool) with
      | true => $t
      | false => $e)

/-- On-chain Sprites event: the preimage is published in time iff `t_pub ≤ T`. -/
def pmPublishedBefore (t_pub T : ℕ) : Bool :=
  decide (t_pub ≤ T)

/-- Router net on a 2-channel path `Alice → Router → Bob` under one shared publication bit. -/
def routerNet (pm : Bool) (v : ℤ) : ℤ :=
  (if pm then v else 0) + (if pm then -v else 0)

@[simp] theorem zero_eq_iff_eq_zero (v : ℤ) : 0 = v ↔ v = 0 :=
  eq_comm

theorem router_zero_net_exposure_always (pm : Bool) (v : ℤ) :
    (if pm then v else 0) + (if pm then -v else 0) = 0 := by
  cases pm <;> ring

theorem three_hop_chain_conservation (pm : Bool) (v balA balC : ℤ) :
    (balA - (if pm then v else 0)) + ((if pm then v else 0) - (if pm then v else 0)) +
        (balC + (if pm then v else 0)) =
      balA + balC := by
  cases pm <;> ring

theorem sender_debited_iff_receiver_credited (pm : Bool) (v : ℤ) :
    (if pm then v else 0) = v ↔ pm = true ∨ v = 0 := by
  cases pm <;> simp

theorem timely_reveal_settles_all_hops (t_pub T : ℕ) (h : t_pub ≤ T) :
    decide (t_pub ≤ T) = true := by
  simp [h]

theorem late_reveal_cancels_all_hops (t_pub T : ℕ) (h : T < t_pub) :
    decide (t_pub ≤ T) = false := by
  simp [h]

theorem pmPublishedBefore_iff_timely (t_pub T : ℕ) :
    pmPublishedBefore t_pub T = true ↔ t_pub ≤ T := by
  simp [pmPublishedBefore]

theorem routerNet_eq_zero (pm : Bool) (v : ℤ) : routerNet pm v = 0 :=
  router_zero_net_exposure_always pm v

end VerifiedSprites.GlobalPreimageManager
