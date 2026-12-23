import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3

/-- Cota unificada en c = 2 (tanto q no central como q central):
    si F^4 = p^e (p primo impar) divide a Dq^2 = M^2 - Cq^2 con M, Cq impares, gcd(p, M) = 1 y Dq ≠ 0,
    entonces F^4 < M (dando F^4 * G < Q * W con M = (Q/G)*W, y F^4 < W en q central).
    Teorema #615 del Índice Maestro de MILO (FORMAL_N3/AuditoriaSeccion8_13.lean, líneas 108-184). -/
theorem cota_F4G_lt_QW_c2
    (p e M Cq Dq : ℕ)
    (hp : Nat.Prime p)
    (hp2 : p ≠ 2)
    (hM_odd : M % 2 = 1)
    (hCq_odd : Cq % 2 = 1)
    (hcop : Nat.Coprime p M)
    (hDq : 0 < Dq)
    (hpyth : Cq ^ 2 + Dq ^ 2 = M ^ 2)
    (hdvd : p ^ e ∣ Dq ^ 2) :
    p ^ e < M := by
  have hCq_lt_M : Cq < M := by
    have hDq2 : 0 < Dq ^ 2 := pow_pos hDq 2
    have hlt : Cq ^ 2 < M ^ 2 := by omega
    by_contra hge
    have hle : M ≤ Cq := by omega
    have := Nat.pow_le_pow_left hle 2
    omega
  have hprod : (M - Cq) * (M + Cq) = Dq ^ 2 := by
    have hle : Cq ≤ M := le_of_lt hCq_lt_M
    have hadd : (M - Cq) * (M + Cq) + Cq ^ 2 = M ^ 2 := by
      set d := M - Cq
      have hM : M = d + Cq := (Nat.sub_add_cancel hle).symm
      rw [hM]; ring
    omega
  have hdvd_prod : p ^ e ∣ (M - Cq) * (M + Cq) := by rw [hprod]; exact hdvd
  have hnot_both : ¬ (p ∣ M - Cq ∧ p ∣ M + Cq) := by
    intro ⟨h1, h2⟩
    have hsum : p ∣ (M - Cq) + (M + Cq) := Nat.dvd_add h1 h2
    have hrew : (M - Cq) + (M + Cq) = 2 * M := by omega
    rw [hrew] at hsum
    have hp_cop2 : Nat.Coprime p 2 := by
      rw [hp.coprime_iff_not_dvd]
      intro h2'
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
      have hge : 2 ≤ p := hp.two_le
      exact hp2 (le_antisymm hle hge)
    have hpM : p ∣ M := hp_cop2.dvd_of_dvd_mul_left hsum
    have hg : p ∣ Nat.gcd p M := Nat.dvd_gcd (dvd_refl p) hpM
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hone : p ^ e ∣ M - Cq ∨ p ^ e ∣ M + Cq := by
    cases e with
    | zero => left; simp
    | succ k =>
      have hp_prod : p ∣ (M - Cq) * (M + Cq) :=
        dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hdvd_prod
      rcases hp.dvd_mul.mp hp_prod with h1 | h2
      · left
        have hnot2 : ¬ (p ∣ M + Cq) := fun h => hnot_both ⟨h1, h⟩
        have hcop2 : Nat.Coprime (p ^ (k + 1)) (M + Cq) :=
          (hp.coprime_iff_not_dvd.mpr hnot2).pow_left (k + 1)
        exact hcop2.dvd_of_dvd_mul_right hdvd_prod
      · right
        have hnot1 : ¬ (p ∣ M - Cq) := fun h => hnot_both ⟨h, h2⟩
        have hcop1 : Nat.Coprime (p ^ (k + 1)) (M - Cq) :=
          (hp.coprime_iff_not_dvd.mpr hnot1).pow_left (k + 1)
        exact hcop1.dvd_of_dvd_mul_left hdvd_prod
  have hpe_cop2 : Nat.Coprime (p ^ e) 2 := by
    have hp_cop2 : Nat.Coprime p 2 := by
      rw [hp.coprime_iff_not_dvd]
      intro h2'
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
      have hge : 2 ≤ p := hp.two_le
      exact hp2 (le_antisymm hle hge)
    exact hp_cop2.pow_left e
  rcases hone with h1 | h2
  · have heven : 2 ∣ M - Cq := by omega
    have h2pe : 2 * p ^ e ∣ M - Cq := hpe_cop2.symm.mul_dvd_of_dvd_of_dvd heven h1
    have hpos : 0 < M - Cq := by omega
    have hle : 2 * p ^ e ≤ M - Cq := Nat.le_of_dvd hpos h2pe
    omega
  · have heven : 2 ∣ M + Cq := by omega
    have h2pe : 2 * p ^ e ∣ M + Cq := hpe_cop2.symm.mul_dvd_of_dvd_of_dvd heven h2
    have hpos : 0 < M + Cq := by omega
    have hle : 2 * p ^ e ≤ M + Cq := Nat.le_of_dvd hpos h2pe
    omega

#print axioms cota_F4G_lt_QW_c2

end CuadradosMagicos3x3.Nivel3
