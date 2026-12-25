import Mathlib
import Conjectures.Collatz.BasinTimeOrder
import Conjectures.Collatz.EscapeTail
import Conjectures.Collatz.PeakLength
import Conjectures.Collatz.PeakHarmonic
import Conjectures.Collatz.ReturnBand
import Conjectures.Collatz.ReturnError
import Conjectures.Collatz.ReturnLayer
import Conjectures.Collatz.ArcModEight

/-!
Small adapters for the public Collatz theorems. See README.md and index.json
for sources, hashes, hypotheses and the pinned revision of goldbach-proofs.
The definitions here are local to this file. In particular R counts shortcut steps.
-/

namespace CollatzReuse

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def R (n x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
def reaches (x y : ℕ) : Prop := ∃ n, R n x = y
def strip (n : ℕ) : Finset ℕ := Finset.Ico (2 ^ n) (2 ^ (n + 1))
def odds (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => R i x % 2 = 1)
def K (n x : ℕ) : ℕ := (odds n x).card
def layer (n k : ℕ) : Finset ℕ := (strip n).filter (fun x => K n x = k)
def fibre (n y : ℕ) : ℕ := ((strip n).filter (fun x => R n x = y)).card
def q (k : ℕ) : ℕ := 2 * 3 ^ (k - 1)

/-- Two targets incomparable by forward reachability have disjoint basins. -/
theorem disjoint_basins {a b : ℕ} (hab : ¬reaches a b) (hba : ¬reaches b a) :
    Disjoint {x | reaches x a} {x | reaches x b} := by
  refine Set.disjoint_left.mpr ?_
  intro x hxa hxb
  exact (Conjectures.Collatz.BasinTimeOrder x a b hxa hxb).elim hab hba

/-- Transfer a binomial upper tail to whole layers of a dyadic strip. -/
theorem layer_tail (n t : ℕ) (ht : 11 * n ≤ 20 * t) (hn : t ≤ n) :
    (∑ i ∈ Finset.range (n + 1 - t), ((layer n (t + i)).card : ℝ)) ≤
      (11 / 2 : ℝ) * ((layer n t).card : ℝ) := by
  have size (k : ℕ) : (layer n k).card = n.choose k :=
    Conjectures.Collatz.ReturnLayer n k
  simp only [size]
  exact Conjectures.Collatz.EscapeTail n t ht hn

/-- A witness in a positive layer supplies all endpoint conditions for ReturnError.
The count includes every seed of the strip with the same endpoint. -/
theorem fibre_bound {n x : ℕ} (hx : x ∈ strip n) (hk : 0 < K n x) :
    let k := K n x
    let y := R n x
    q k * fibre n y ≤ n.choose k + q k * n.choose (k - 1) ∧
    n.choose k ≤ q k * fibre n y + q k * n.choose (k - 1) := by
  have h : (K n x = 0 ∧ R n x = 1) ∨
      (0 < K n x ∧ 3 ^ K n x < R n x ∧ R n x < 2 * 3 ^ K n x ∧ R n x % 3 ≠ 0) :=
    Conjectures.Collatz.ReturnBand n x hx
  rcases h with ⟨h0, _⟩ | ⟨_, hlo, hhi, hu⟩
  · exact False.elim ((Nat.ne_of_gt hk) h0)
  · exact Conjectures.Collatz.ReturnError n (K n x) (R n x) hk hlo hhi hu

/-- Any positive return has a nonzero odd count and a strict lower time bound.
A need not be the least period. -/
theorem return_window {x A : ℕ} (hx : x ≥ 1) (hA : A > 0) (hr : R A x = x) :
    0 < K A x ∧
    Real.log 3 / Real.log 2 * (K A x : ℝ) < (A : ℝ) ∧ A ≤ 2 * K A x := by
  have hu : A ≤ 2 * K A x := Conjectures.Collatz.PeakLength x A hx hA hr
  have hd : 0 < (A : ℝ) - Real.log 3 / Real.log 2 * (K A x : ℝ) :=
    (Conjectures.Collatz.PeakHarmonic x A hx hA hr).1
  exact ⟨by omega, sub_pos.mp hd, hu⟩

/-- An odd edge costs at least one excess division iff its source is 5 modulo 8. -/
theorem positive_excess_iff {x y a : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (ha : 0 < a) (hedge : 2 ^ a * y = 3 * x + 1) :
    0 < a - 2 ↔ x % 8 = 5 := by
  have h := Conjectures.Collatz.ArcModEight x y a hx hy ha hedge
  omega

end CollatzReuse
