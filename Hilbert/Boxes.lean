import Std
/-! Integral interval tests from §4 of the draft.
The scale is 400000. Truncated subtraction is harmless because each test
includes a proof that the resulting slack is positive. All computations use
Lean kernel reduction. This does not verify the estimates leading to the tests. -/
namespace Hilbert.Boxes

def scale : Nat := 400000
def beta (d : Nat) : Nat :=
  if d = 0 then scale/2 else scale/4 + ((d+1)*(d+2)/2)*(scale/1000)
def a (j : Nat) := (j+1)*(scale/16000)
def lower (c z j : Nat) := 499 * max (400*z) (25*j+400*c-488)
def linear (d j : Nat) :=
  if d = 0 then 3*a j + 2*beta d else a j + beta d
def slack (c d z j : Nat) := lower c z j - linear d j
def test (c d z j : Nat) : Bool :=
  let b := slack c d z j
  let r := a j + beta d
  decide (0 < b ∧ (if d = 0 then 72 else 9)*(j+1)*(j+1)*r*r*scale < 512*b*b*b)

def row (j : Nat) : Bool :=
  test 2 2 3 j && test 3 10 3 j && test 11 30 11 j && test 31 0 31 j

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem certificate : (List.range 2560).all row = true := by
  decide +kernel

theorem normalized (j : Nat) (hj : j < 2560) :
    test 2 2 3 j = true ∧ test 3 10 3 j = true ∧
    test 11 30 11 j = true ∧ test 31 0 31 j = true := by
  have h := List.all_eq_true.mp certificate j (List.mem_range.mpr hj)
  simpa only [row, Bool.and_eq_true, and_assoc] using h

theorem meaning (c d z j : Nat) (h : test c d z j = true) :
    linear d j < lower c z j ∧
    (if d = 0 then 72 else 9)*(j+1)^2*(a j + beta d)^2*scale <
      512*(lower c z j - linear d j)^3 := by
  simp only [test, decide_eq_true_eq, slack] at h
  refine ⟨by omega, ?_⟩
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using h.2
end Hilbert.Boxes
