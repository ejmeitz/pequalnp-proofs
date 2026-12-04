import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139306 :
    ∀ (N : ℕ) (μ : (Fin N → Bool) → ℚ) (f : (Fin N → Bool) → Bool),
      (∀ x : Fin N → Bool, 0 ≤ μ x) →
      (∀ g h : (Fin N → Bool) → ℚ, Monotone g → Monotone h →
        (Finset.univ.sum (fun x : Fin N → Bool => μ x * g x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * h x))
          ≤ (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (g x * h x)))) →
      Monotone f →
      (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)))
          - (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0))) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0)))
        ≤ Finset.univ.sum (fun i : Fin N =>
            (Finset.univ.sum (fun x : Fin N → Bool => μ x)) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0)))
            - (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if f x = true then (1 : ℚ) else 0))) * (Finset.univ.sum (fun x : Fin N → Bool => μ x * (if x i = true then (1 : ℚ) else 0)))) := by
  intro N μ f _ hA hf
  have bl : ∀ a b : Bool, a ≤ b → a = true → b = true := by decide
  let F : (Fin N → Bool) → ℚ := fun x => if f x = true then 1 else 0
  let X : Fin N → (Fin N → Bool) → ℚ := fun i x => if x i = true then 1 else 0
  let H : (Fin N → Bool) → ℚ := fun x => (∑ i, X i x) - F x
  have hle : ∀ x y : Fin N → Bool, x ≤ y → ∀ i, X i x ≤ X i y := by
    intro x y hxy i
    by_cases hxi : x i = true
    · simp [X, hxi, bl _ _ (hxy i) hxi]
    · simp only [X, hxi]; split_ifs <;> simp_all
  have hFm : Monotone F := by
    intro x y hxy
    by_cases hx : f x = true
    · simp [F, hx, bl _ _ (hf hxy) hx]
    · simp only [F, hx]; split_ifs <;> simp_all
  have hHm : Monotone H := by
    intro x y hxy
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle x y hxy i)
    by_cases hfx : f x = true
    · simp only [H, F, hfx, bl _ _ (hf hxy) hfx, if_pos]
      linarith
    · by_cases hfy : f y = true
      · obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
          by_contra h
          push Not at h
          exact hfx ((funext h : x = y) ▸ hfy)
        have hxj : x j = false := by
          cases hxj : x j
          · rfl
          · exact absurd (bl _ _ (hxy j) hxj ▸ hxj) hj
        have hyj : y j = true := by
          cases hyj : y j
          · exact absurd (hxj.trans hyj.symm) hj
          · rfl
        have hsplit : ∀ z : Fin N → Bool, (∑ i, X i z) = X j z + ∑ i ∈ Finset.univ.erase j, X i z :=
          fun z => (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have h3 : ∑ i ∈ Finset.univ.erase j, X i x ≤ ∑ i ∈ Finset.univ.erase j, X i y :=
          Finset.sum_le_sum (fun i _ => hle x y hxy i)
        have h1 : X j x = 0 := by simp [X, hxj]
        have h2 : X j y = 1 := by simp [X, hyj]
        have e1 : F x = 0 := by simp [F, hfx]
        have e2 : F y = 1 := by simp [F, hfy]
        show (∑ i, X i x) - F x ≤ (∑ i, X i y) - F y
        rw [hsplit x, hsplit y, h1, h2, e1, e2]
        linarith
      · have e1 : F x = 0 := by simp [F, hfx]
        have e2 : F y = 0 := by simp [F, hfy]
        show (∑ i, X i x) - F x ≤ (∑ i, X i y) - F y
        rw [e1, e2]; linarith
  have key := hA F H hFm hHm
  have eFF : ∀ x, F x * F x = F x := by intro x; simp only [F]; split_ifs <;> norm_num
  have eFX : ∀ i x, F x * X i x = (if f x = true ∧ x i = true then (1 : ℚ) else 0) := by
    intro i x; simp only [F, X]; split_ifs <;> simp_all
  have sH : (∑ x, μ x * H x) = (∑ i, ∑ x, μ x * X i x) - ∑ x, μ x * F x := by
    simp only [H, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  have sFH : (∑ x, μ x * (F x * H x)) =
      (∑ i, ∑ x, μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0)) - ∑ x, μ x * F x := by
    have : ∀ x, μ x * (F x * H x) =
        (∑ i, μ x * (if f x = true ∧ x i = true then (1 : ℚ) else 0)) - μ x * F x := by
      intro x
      simp only [H, mul_sub, Finset.mul_sum, eFF, ← eFX]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_sub_distrib, Finset.sum_comm]
  rw [sH, sFH] at key
  set Z := ∑ x, μ x
  set A := ∑ x, μ x * F x
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hX' : ∀ i, (∑ x, μ x * (if x i = true then (1 : ℚ) else 0)) = ∑ x, μ x * X i x := fun i => rfl
  simp only [hX']
  nlinarith [key]
