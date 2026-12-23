import Teorema615CotaF4GQW
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MILO.Teorema615Verificado

/-- Motor 1: Puente multiplicativo en c = 2:
    con F^4 = p^e < M y M = Q0 * W, Q = G * Q0 (G > 0), se obtiene F^4 * G < Q * W;
    y en el caso q central (Q0 = 1, M = W), se obtiene directamente F^4 < W. -/
theorem puente_multiplicativo_c2_615 (F G Q Q0 W M : ℕ)
    (hG : 0 < G) (hQ : Q = G * Q0) (hM : M = Q0 * W) (hF4 : F ^ 4 < M) :
    F ^ 4 * G < Q * W ∧ (Q0 = 1 → F ^ 4 < W) := by
  constructor
  · have hmul : F ^ 4 * G < M * G := Nat.mul_lt_mul_of_pos_right hF4 hG
    have hrew : M * G = Q * W := by rw [hM, hQ]; ring
    omega
  · intro h1
    rw [h1, one_mul] at hM
    omega

/-- Motor 2: Paridad fina en la terna pitagórica Cq^2 + Dq^2 = M^2 con M, Cq impares:
    4 ∣ Dq y uno de M ± Cq es múltiplo de 4 mientras el otro es ≡ 2 (mod 4). -/
theorem paridad_fina_terna_615 (M Cq Dq : ℕ)
    (hM_odd : M % 2 = 1) (hCq_odd : Cq % 2 = 1) (hDq : 0 < Dq)
    (hpyth : Cq ^ 2 + Dq ^ 2 = M ^ 2) :
    Cq < M ∧ (4 : ℕ) ∣ Dq ∧
    (((M - Cq) % 4 = 0 ∧ (M + Cq) % 4 = 2) ∨ ((M - Cq) % 4 = 2 ∧ (M + Cq) % 4 = 0)) := by
  have hCq_lt_M : Cq < M := by
    have hDq2 : 0 < Dq ^ 2 := pow_pos hDq 2
    by_contra hge
    have hle : M ≤ Cq := by omega
    have := Nat.pow_le_pow_left hle 2
    omega
  have h4Dq : (4 : ℕ) ∣ Dq := by
    have hmod : (Cq ^ 2 + Dq ^ 2) % 16 = (M ^ 2) % 16 := congrArg (· % 16) hpyth
    have hCq_sq : (Cq % 8) ^ 2 % 8 = 1 := by
      have : Cq % 8 = 1 ∨ Cq % 8 = 3 ∨ Cq % 8 = 5 ∨ Cq % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have hM_sq : (M % 8) ^ 2 % 8 = 1 := by
      have : M % 8 = 1 ∨ M % 8 = 3 ∨ M % 8 = 5 ∨ M % 8 = 7 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have h8 : (Cq ^ 2) % 8 = 1 ∧ (M ^ 2) % 8 = 1 := by
      constructor
      · rw [sq, Nat.mul_mod, ← sq]; exact hCq_sq
      · rw [sq, Nat.mul_mod, ← sq]; exact hM_sq
    have hDq2_8 : (Dq ^ 2) % 8 = 0 := by omega
    have h4 : Dq % 4 = 0 := by
      have hr : Dq % 4 = 0 ∨ Dq % 4 = 1 ∨ Dq % 4 = 2 ∨ Dq % 4 = 3 := by omega
      have hsq : (Dq ^ 2) % 8 = ((Dq % 8) ^ 2) % 8 := by rw [sq, Nat.mul_mod, ← sq]
      have hr8 : Dq % 8 = 0 ∨ Dq % 8 = 1 ∨ Dq % 8 = 2 ∨ Dq % 8 = 3 ∨
                 Dq % 8 = 4 ∨ Dq % 8 = 5 ∨ Dq % 8 = 6 ∨ Dq % 8 = 7 := by omega
      rcases hr8 with h | h | h | h | h | h | h | h <;> rw [h] at hsq <;> omega
    exact Nat.dvd_of_mod_eq_zero h4
  refine ⟨hCq_lt_M, h4Dq, ?_⟩
  omega

/-- Motor 3: Refinamiento óptimo p^e + 4 ≤ M cuando e ≥ 1 (mejorando p^e < M de #615). -/
theorem refinamiento_optimo_mas4_615
    (p e M Cq Dq : ℕ)
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (hM_odd : M % 2 = 1) (hCq_odd : Cq % 2 = 1)
    (hcop : Nat.Coprime p M) (hDq : 0 < Dq)
    (hpyth : Cq ^ 2 + Dq ^ 2 = M ^ 2)
    (hdvd : p ^ e ∣ Dq ^ 2) :
    p ^ e + 4 ≤ M := by
  have hlt : p ^ e < M :=
    CuadradosMagicos3x3.Nivel3.cota_F4G_lt_QW_c2 p e M Cq Dq hp hp2 hM_odd hCq_odd hcop hDq hpyth hdvd
  have hp_odd : p % 2 = 1 := by
    have h2le : 2 ≤ p := hp.two_le
    by_contra hne
    have h2p : 2 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp h2p with h1 | h2
    · omega
    · exact hp2 h2.symm
  have hpe_odd : (p ^ e) % 2 = 1 := by
    have hodd_pow : ∀ n : ℕ, (p ^ n) % 2 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    exact hodd_pow e
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_cop2 : Nat.Coprime p 2 := by
    rw [hp.coprime_iff_not_dvd]
    intro h2'
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
    omega
  have hpe3 : 3 ≤ p ^ e := by
    calc 3 ≤ p := hp3
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  by_contra hlt4
  have hMeq : M = p ^ e + 2 := by omega
  have hpar := paridad_fina_terna_615 M Cq Dq hM_odd hCq_odd hDq hpyth
  have hCq_lt_M : Cq < M := hpar.1
  have hprod : (M - Cq) * (M + Cq) = Dq ^ 2 := by
    have hadd : (M - Cq) * (M + Cq) + Cq ^ 2 = M ^ 2 := by
      set d := M - Cq
      have hM : M = d + Cq := (Nat.sub_add_cancel (le_of_lt hCq_lt_M)).symm
      rw [hM]; ring
    omega
  have hdvd_prod : p ^ e ∣ (M - Cq) * (M + Cq) := by rw [hprod]; exact hdvd
  have hnot_both : ¬ (p ∣ M - Cq ∧ p ∣ M + Cq) := by
    intro ⟨h1, h2⟩
    have hsum : p ∣ (M - Cq) + (M + Cq) := Nat.dvd_add h1 h2
    have hrew : (M - Cq) + (M + Cq) = 2 * M := by omega
    rw [hrew] at hsum
    have hpM : p ∣ M := hp_cop2.dvd_of_dvd_mul_left hsum
    have hg : p ∣ Nat.gcd p M := Nat.dvd_gcd (dvd_refl p) hpM
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hone : p ^ e ∣ M - Cq ∨ p ^ e ∣ M + Cq := by
    have hp_prod : p ∣ (M - Cq) * (M + Cq) :=
      dvd_trans (dvd_pow_self p (by omega)) hdvd_prod
    rcases hp.dvd_mul.mp hp_prod with h1 | h2
    · left
      have hnot2 : ¬ (p ∣ M + Cq) := fun h => hnot_both ⟨h1, h⟩
      have hcop2 : Nat.Coprime (p ^ e) (M + Cq) :=
        (hp.coprime_iff_not_dvd.mpr hnot2).pow_left e
      exact hcop2.dvd_of_dvd_mul_right hdvd_prod
    · right
      have hnot1 : ¬ (p ∣ M - Cq) := fun h => hnot_both ⟨h, h2⟩
      have hcop1 : Nat.Coprime (p ^ e) (M - Cq) :=
        (hp.coprime_iff_not_dvd.mpr hnot1).pow_left e
      exact hcop1.dvd_of_dvd_mul_left hdvd_prod
  have hpe_cop2 : Nat.Coprime (p ^ e) 2 := hp_cop2.pow_left e
  rcases hone with h1 | h2
  · have h2pe : 2 * p ^ e ∣ M - Cq := hpe_cop2.symm.mul_dvd_of_dvd_of_dvd (by omega) h1
    have hle : 2 * p ^ e ≤ M - Cq := Nat.le_of_dvd (by omega) h2pe
    omega
  · have h2pe : 2 * p ^ e ∣ M + Cq := hpe_cop2.symm.mul_dvd_of_dvd_of_dvd (by omega) h2
    obtain ⟨k, hk⟩ := h2pe
    have hk1 : k = 1 := by
      have hkpos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      by_contra hne1
      have hk2 : 2 ≤ k := by omega
      have hge : 2 * p ^ e * 2 ≤ 2 * p ^ e * k := Nat.mul_le_mul_left _ hk2
      omega
    rw [hk1, mul_one] at hk
    have hsub : M - Cq = 4 := by omega
    rw [hsub, hk] at hprod
    -- 4 * (2 * p^e) = Dq^2, pero 4 ∣ Dq implica 16 ∣ Dq^2, luego 2 ∣ p^e, contradicción.
    obtain ⟨j, hj⟩ := hpar.2.1
    rw [hj] at hprod
    have h8 : 8 * p ^ e = 16 * j ^ 2 := by nlinarith
    omega

/-- Motor 4: Familia infinita extremal M = p^(2r) + 4 que alcanza exactamente la cota del Motor 3,
    más testigos concretos para p = 3, 5 (incluyendo F^4 = 5^4 = 625). -/
theorem familia_extremal_optima_615 :
    (∀ p r : ℕ, Nat.Prime p → p ≠ 2 → 1 ≤ r →
      let M := p ^ (2 * r) + 4
      let Cq := p ^ (2 * r) - 4
      let Dq := 4 * p ^ r
      M % 2 = 1 ∧ Cq % 2 = 1 ∧ Nat.Coprime p M ∧ 0 < Dq ∧
      Cq ^ 2 + Dq ^ 2 = M ^ 2 ∧ p ^ (2 * r) ∣ Dq ^ 2 ∧ M = p ^ (2 * r) + 4) ∧
    (5 ^ 2 + 12 ^ 2 = 13 ^ 2 ∧ 21 ^ 2 + 20 ^ 2 = 29 ^ 2 ∧ 621 ^ 2 + 100 ^ 2 = 629 ^ 2) := by
  refine ⟨?_, by norm_num⟩
  intro p r hp hp2 hr
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by
    by_contra hne
    have h2p : 2 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp h2p with h1 | h2
    · omega
    · exact hp2 h2.symm
  have hpe_odd : (p ^ (2 * r)) % 2 = 1 := by
    have hodd_pow : ∀ n : ℕ, (p ^ n) % 2 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    exact hodd_pow (2 * r)
  have hge9 : 9 ≤ p ^ (2 * r) := by
    calc 9 = 3 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    _ ≤ p ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcop : Nat.Coprime p (p ^ (2 * r) + 4) := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hpow : p ∣ p ^ (2 * r) := dvd_pow_self p (by omega)
    have h4 : p ∣ 4 := (Nat.dvd_add_right hpow).mp hd
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) h4
    have hp3eq : p = 3 := by omega
    rw [hp3eq] at h4
    exact absurd h4 (by decide)
  refine ⟨by omega, by omega, hcop, by positivity, ?_, ?_, rfl⟩
  · have hpr : (p ^ r) ^ 2 = p ^ (2 * r) := by rw [← pow_mul]; ring_nf
    set A := p ^ (2 * r)
    have hA4 : 4 ≤ A := by omega
    zify [hA4]
    rw [← hpr]
    push_cast
    ring
  · refine ⟨16, ?_⟩
    have hpr : (p ^ r) ^ 2 = p ^ (2 * r) := by rw [← pow_mul]; ring_nf
    calc (4 * p ^ r) ^ 2 = 16 * (p ^ r) ^ 2 := by ring
    _ = p ^ (2 * r) * 16 := by rw [hpr, mul_comm]

/-- Motor 5: Necesidad de las tres hipótesis clave de #615 (p ≠ 2, gcd(p, M) = 1 y Cq impar). -/
theorem necesidad_hipotesis_615 :
    (15 ^ 2 + 8 ^ 2 = 17 ^ 2 ∧ 2 ^ 6 ∣ 8 ^ 2 ∧ ¬ (2 ^ 6 < 17)) ∧
    (15 ^ 2 + 20 ^ 2 = 25 ^ 2 ∧ 5 ^ 2 ∣ 20 ^ 2 ∧ ¬ (5 ^ 2 < 25)) ∧
    (4 ^ 2 + 3 ^ 2 = 5 ^ 2 ∧ 3 ^ 2 ∣ 3 ^ 2 ∧ ¬ (3 ^ 2 < 5)) := by
  refine ⟨⟨by norm_num, by decide, by norm_num⟩,
          ⟨by norm_num, by decide, by norm_num⟩,
          ⟨by norm_num, by decide, by norm_num⟩⟩

/-- Teorema Maestro del paquete 96 (Teorema #615 de MILO). -/
theorem teorema_615_maestro :
    (∀ p e M Cq Dq : ℕ, Nat.Prime p → p ≠ 2 → M % 2 = 1 → Cq % 2 = 1 →
      Nat.Coprime p M → 0 < Dq → Cq ^ 2 + Dq ^ 2 = M ^ 2 → p ^ e ∣ Dq ^ 2 → p ^ e < M) ∧
    (∀ p e M Cq Dq : ℕ, Nat.Prime p → p ≠ 2 → 1 ≤ e → M % 2 = 1 → Cq % 2 = 1 →
      Nat.Coprime p M → 0 < Dq → Cq ^ 2 + Dq ^ 2 = M ^ 2 → p ^ e ∣ Dq ^ 2 → p ^ e + 4 ≤ M) ∧
    (∀ F G Q Q0 W M : ℕ, 0 < G → Q = G * Q0 → M = Q0 * W → F ^ 4 < M → F ^ 4 * G < Q * W) := by
  refine ⟨CuadradosMagicos3x3.Nivel3.cota_F4G_lt_QW_c2,
          refinamiento_optimo_mas4_615,
          fun F G Q Q0 W M hG hQ hM hF4 => (puente_multiplicativo_c2_615 F G Q Q0 W M hG hQ hM hF4).1⟩

#print axioms CuadradosMagicos3x3.Nivel3.cota_F4G_lt_QW_c2
#print axioms puente_multiplicativo_c2_615
#print axioms paridad_fina_terna_615
#print axioms refinamiento_optimo_mas4_615
#print axioms familia_extremal_optima_615
#print axioms necesidad_hipotesis_615
#print axioms teorema_615_maestro

end MILO.Teorema615Verificado
