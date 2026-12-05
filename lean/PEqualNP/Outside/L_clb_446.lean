import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_clb_246

theorem PEqualNP.Outside.L_clb_446 :
    ∀ (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo C →
      (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 118 →
      (∀ x : Fin ((2 ^ 127 - 1) ^ 2 * ((2 ^ 127 - 1) ^ 2 - 1) / 2) → Bool,
        (C.eval (List.ofFn x) = true ↔
          (∃ K : Finset (Fin ((2 ^ 127 - 1) ^ 2)), K.card = 3706 ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
            (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) →
      2 ^ 4380 ≤ C.size + 121 := by
  intro C hC hNot hEval
  have hq : Nat.Prime (2 ^ 127 - 1) := by
    have := lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)
    simpa [mersenne] using this
  have h := PEqualNP.Outside.L_clb_246 (2 ^ 127 - 1) 2 (2 ^ 118)
    ((2 ^ 127 - 1) ^ 2 * ((2 ^ 127 - 1) ^ 2 - 1) / ((2 ^ 127 - 1) * (2 ^ 127 - 1 - 1)) / (2 * 2 ^ 118))
    52 6 141 267 3706 60 118 C hq (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    (by norm_num)
    (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC hNot hEval
  have hlog : Nat.log 2 (2 ^ 127 - 1) = 126 := by
    rw [Nat.log_eq_iff (Or.inl (by norm_num))]
    constructor <;> norm_num
  rw [hlog] at h
  have hb : 2 ^ 4380 ≤ ((2 ^ 127 - 1) / (16 * 3706 * 60 ^ 4 * (126 + 1) ^ 2)) ^ 60 := by
    decide +kernel
  exact hb.trans (h.trans (by omega))
