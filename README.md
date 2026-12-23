# Teorema #615 de MILO — Cota pitagórica unificada $p^e < M$ y refinamiento óptimo $p^e + 4 \le M$ en $c = 2$ (`cota_F4G_lt_QW_c2`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)  
**Fecha / Date:** 2026-12-23  
**Fuente oficial en MILO / Official source in MILO:** `FORMAL_N3/AuditoriaSeccion8_13.lean` (Sección 8.13, líneas 108–184)  
**Identificador formal / Formal identifier:** `CuadradosMagicos3x3.Nivel3.cota_F4G_lt_QW_c2`  
**Verificación / Verification:** Lean 4.36.0 + Mathlib (`EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy 1.14.0 (`ALL_OK`).

---

## Español

### Enunciado formal

Sean $p, e, M, C_q, D_q \in \mathbb{N}$ tales que $p$ es primo impar ($p \neq 2$), $M$ y $C_q$ son impares, $\gcd(p, M) = 1$, $D_q > 0$, $C_q^2 + D_q^2 = M^2$ y $p^e \mid D_q^2$. Entonces:

$$p^e < M.$$

En la rama $c = 2$ de Nivel 3 ($F^4 = p^e$), esto implica $F^4 G < Q W$ cuando $M = (Q/G) W$ ($q$ no central) y $F^4 < W$ cuando $M = W$ ($q$ central).

### Extensión estructural certificada (Motores 1–5 y Teorema Maestro)

1. **Motor 1 (`puente_multiplicativo_c2_615`):** derivación directa de $F^4 G < Q W$ y de $F^4 < W$ en $c = 2$.
2. **Motor 2 (`paridad_fina_terna_615`):** prueba de $C_q < M$, $4 \mid D_q$ y paridad complementaria módulo $4$ de $M \pm C_q$.
3. **Motor 3 (`refinamiento_optimo_mas4_615`):** mejora estricta de la cota hasta el umbral óptimo $p^e + 4 \le M$ para todo $e \ge 1$.
4. **Motor 4 (`familia_extremal_optima_615`):** familia infinita extremal $(C_q, D_q, M) = (p^{2r} - 4, 4 p^r, p^{2r} + 4)$ que alcanza $M = p^{2r} + 4$ para todo primo impar $p$ y $r \ge 1$.
5. **Motor 5 (`necesidad_hipotesis_615`):** tres contraejemplos certificados que prueban la necesidad de $p \neq 2$, $\gcd(p, M) = 1$ y $C_q$ impar.

### Delimitación honesta del alcance

Certifica incondicionalmente el Teorema `#615`, el refinamiento óptimo $p^e + 4 \le M$, la familia extremal $M = p^{2r} + 4$ y la necesidad de las hipótesis. No cierra globalmente $c = 2$, Nivel 3 ($N_3$) ni el problema $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English

### Formal statement

Let $p, e, M, C_q, D_q \in \mathbb{N}$ be such that $p$ is an odd prime ($p \neq 2$), $M$ and $C_q$ are odd, $\gcd(p, M) = 1$, $D_q > 0$, $C_q^2 + D_q^2 = M^2$, and $p^e \mid D_q^2$. Then:

$$p^e < M.$$

### Certified structural extension (Engines 1–5 and Master Theorem)

1. **Engine 1 (`puente_multiplicativo_c2_615`):** multiplicative bridge yielding $F^4 G < Q W$ and $F^4 < W$ in $c = 2$.
2. **Engine 2 (`paridad_fina_terna_615`):** proves $C_q < M$, $4 \mid D_q$, and complementary modulo $4$ residues of $M \pm C_q$.
3. **Engine 3 (`refinamiento_optimo_mas4_615`):** sharp refinement $p^e + 4 \le M$ for all $e \ge 1$.
4. **Engine 4 (`familia_extremal_optima_615`):** infinite extremal family $(C_q, D_q, M) = (p^{2r} - 4, 4 p^r, p^{2r} + 4)$ attaining $M = p^{2r} + 4$.
5. **Engine 5 (`necesidad_hipotesis_615`):** three counterexamples proving necessity of $p \neq 2$, $\gcd(p, M) = 1$, and oddness of $C_q$.

### Honest scope

Unconditionally certifies Theorem `#615`, the sharp bound $p^e + 4 \le M$, its infinite extremal family, and hypothesis necessity. It does not globally close $c = 2$, Level 3 ($N_3$), or the strictly positive $9/9$ magic square of squares problem for $\omega(E) \ge 4$.

---

## Archivos del paquete / Package contents (12 files)

1. `Articulo_Cientifico_Teorema_615.pdf` / `Articulo_Cientifico_Teorema_615.tex`
2. `Demostracion_Completa_Teorema_615.pdf` / `Demostracion_Completa_Teorema_615.tex`
3. `README.md`
4. `Teorema615CotaF4GQW.lean`
5. `Teorema615CotaF4GQWVerificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`
