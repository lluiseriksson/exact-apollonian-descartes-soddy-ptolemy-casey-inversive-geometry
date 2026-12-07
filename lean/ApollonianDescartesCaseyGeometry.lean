/-!
# Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones,
# and Ptolemy-Casey-Pappus-Fuss Circle Geometry

Standalone zero-Mathlib Lean 4.36.0 formalization (`-DwarningAsError=true`, `0 sorry`,
core axioms only) of 26 exact division-free algebraic theorems across five classical pillars:

- Section 2 (Theorems 1-6): Descartes d=2 Vieta involution and discriminant, Complex Descartes
  and mixed bilinear invariance, Soddy d=3 sphere involution and discriminant, universal all-d
  Soddy-Gosset cleared involution, fundamental Apollonian gasket (-1,2,2,3) closed mod-12 / mod-24
  congruence obstruction, and Apollonian O(3,1;Z) matrix isometry + all-N Coxeter-Wilker Gram inverse.
- Section 3 (Theorems 7-11): All-d Darboux polyspherical Minkowski isometry O(d+1,1), all-d Lie
  sphere oriented-contact null quadric O(d+1,2), all-d sphere inversion distance and cross-ratio
  invariance, Mobius complex cross-ratio invariance, and all-d Apollonius orthogonal sphere pencil.
- Section 4 (Theorems 12-16): Complex Ptolemy-Euler SOS and concyclic-order biconditional,
  4x4 concyclic determinant = Im(cross-ratio), Casey 4x4 Heron tangent-length determinant,
  rational stereographic Casey theorem, and Miquel 4-circle cross-ratio product identity.
- Section 5 (Theorems 17-21): All-n Pappus arbelos chain tangency and height law, Archimedes twin
  circles equal-radius and altitude laws, Soddy 1936 hexlet period-6 and opposite-sum conservation,
  Steiner porism rational inversive closures (n=3, 4, 6), and Ford-Farey tangency + mediant Descartes.
- Section 6 (Theorems 22-26): Euler-Chapple (n=3) and Fuss (n=4) bicentric SOS, Fuss (n=6)
  bicentric hexagon normal form and sharp bound 4*r^2 <= 3*R^2, Monge radical axis concurrence and
  coaxal power pencil, all-d power-of-a-point + Stewart-Apollonius midpoint identity, and 4-point
  planar Cayley-Menger determinant vanishing identically over Z^2.
-/

namespace ApollonianDescartesCaseyGeometry

-- ============================================================================
-- SECTION 1: Core Exact Integer, Finite-Sum, Complex, and Determinant Primitives
-- ============================================================================

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_eq_zero_int {x : Int} (h : x ^ 2 = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos : 0 < x ^ 2 := by
      have hsq : x ^ 2 = x * x := by grind
      rw [hsq]
      by_cases hlt : 0 < x
      · exact Int.mul_pos hlt hlt
      · have hneg : 0 < -x := by omega
        have hm : 0 < (-x) * (-x) := Int.mul_pos hneg hneg
        have heq : (-x) * (-x) = x * x := by grind
        omega
    omega

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- Exact Gaussian-integer complex arithmetic on `Int × Int`. -/
def cadd (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)
def csub (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)
def cmul (z w : Int × Int) : Int × Int := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def cconj (z : Int × Int) : Int × Int := (z.1, -z.2)
def cnorm2 (z : Int × Int) : Int := z.1 ^ 2 + z.2 ^ 2

/-- Explicit 3×3 integer determinant. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)

/-- Explicit 4×4 integer determinant via first-row cofactor expansion. -/
def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Int) : Int :=
    a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-- Explicit 5×5 Cayley-Menger determinant for 6 squared edge lengths `(d12,d13,d14,d23,d24,d34)`
    (first row `[0, 1, 1, 1, 1]` cofactor expansion). -/
def detCM4 (d12 d13 d14 d23 d24 d34 : Int) : Int :=
  - det4 1 d12 d13 d14 1 0 d23 d24 1 d23 0 d34 1 d24 d34 0
  + det4 1 0 d13 d14 1 d12 d23 d24 1 d13 0 d34 1 d14 d34 0
  - det4 1 0 d12 d14 1 d12 0 d24 1 d13 d23 d34 1 d14 d24 0
  + det4 1 0 d12 d13 1 d12 0 d23 1 d13 d23 0 1 d14 d24 d34

/-- Descartes 2D quadratic form `Q₂(b₁,b₂,b₃,b₄) = 2*(b₁^2+b₂^2+b₃^2+b₄^2) - (b₁+b₂+b₃+b₄)^2`. -/
def descartesQ2 (b1 b2 b3 b4 : Int) : Int :=
  2 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) - (b1 + b2 + b3 + b4) ^ 2

/-- Soddy-Gosset 3D quadratic form `Q₃(b₁..b₅) = 3*(∑ b_i^2) - (∑ b_i)^2`. -/
def soddyQ3 (b1 b2 b3 b4 b5 : Int) : Int :=
  3 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2) - (b1 + b2 + b3 + b4 + b5) ^ 2

/-- Closed finite-state modular invariant characterizing the fundamental integral Apollonian
    gasket `(-1, 2, 2, 3)` mod 4 and mod 3 (hence mod 12 and mod 24). -/
def isApollonianFundState (a b c d : Int) : Prop :=
  (a % 4 = 2 ∨ a % 4 = 3) ∧ (b % 4 = 2 ∨ b % 4 = 3) ∧
  (c % 4 = 2 ∨ c % 4 = 3) ∧ (d % 4 = 2 ∨ d % 4 = 3) ∧
  a % 4 + b % 4 + c % 4 + d % 4 = 10 ∧
  (a % 3 = 0 ∨ a % 3 = 2) ∧ (b % 3 = 0 ∨ b % 3 = 2) ∧
  (c % 3 = 0 ∨ c % 3 = 2) ∧ (d % 3 = 0 ∨ d % 3 = 2) ∧
  (a % 3 + b % 3 + c % 3 + d % 3 = 4 ∨ a % 3 + b % 3 + c % 3 + d % 3 = 6)

-- ============================================================================
-- SECTION 2: Descartes-Soddy-Gosset Packings, Apollonian O(3,1;Z), and
-- Mod-12/Mod-24 Congruence Obstructions (Theorems 1-6)
-- ============================================================================

/-- **Theorem 1** (`descartes_d2_vieta_involution_and_discriminant`):
    Exact 2D Descartes Circle Theorem quadratic form `Q₂`:
    under the Apollonian Vieta involution `b₄' = 2*(b₁+b₂+b₃) - b₄`,
    (i) `(b₄')' = b₄`; (ii) `Q₂(b₁,b₂,b₃,b₄') = Q₂(b₁,b₂,b₃,b₄)`;
    (iii) `b₄*b₄' + Q₂(b₁,b₂,b₃,b₄) = 2*(b₁^2+b₂^2+b₃^2) - (b₁+b₂+b₃)^2`;
    (iv) exact discriminant `Q₂(b₁,b₂,b₃,b₄) = (b₄ - (b₁+b₂+b₃))^2 - 4*(b₁*b₂+b₂*b₃+b₃*b₁)`. -/
theorem descartes_d2_vieta_involution_and_discriminant (b1 b2 b3 b4 : Int) :
    let b4' := 2 * (b1 + b2 + b3) - b4;
    2 * (b1 + b2 + b3) - b4' = b4 ∧
    descartesQ2 b1 b2 b3 b4' = descartesQ2 b1 b2 b3 b4 ∧
    b4 * b4' + descartesQ2 b1 b2 b3 b4 = 2 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (b1 + b2 + b3) ^ 2 ∧
    descartesQ2 b1 b2 b3 b4 = (b4 - (b1 + b2 + b3)) ^ 2 - 4 * (b1 * b2 + b2 * b3 + b3 * b1) := by
  dsimp only [descartesQ2]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 2** (`complex_descartes_and_mixed_bilinear_invariance`):
    Lagarias-Mallows-Wilks (2002) Complex Descartes Theorem and mixed bilinear invariance:
    for complex curvature-centers `w_k = u_k + i*v_k`, simultaneous Vieta reflection
    `(b₄', u₄', v₄') = (2*(b₁+b₂+b₃)-b₄, 2*(u₁+u₂+u₃)-u₄, 2*(v₁+v₂+v₃)-v₄)` preserves
    identically both real and imaginary parts of `2*∑ w_k^2 - (∑ w_k)^2` and both real and
    imaginary parts of the mixed Lorentz bilinear form `2*∑ b_k*w_k - (∑ b_k)*(∑ w_k)`. -/
theorem complex_descartes_and_mixed_bilinear_invariance
    (b1 b2 b3 b4 u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    let b4' := 2 * (b1 + b2 + b3) - b4;
    let u4' := 2 * (u1 + u2 + u3) - u4;
    let v4' := 2 * (v1 + v2 + v3) - v4;
    let cRe := fun x1 x2 x3 x4 y1 y2 y3 y4 : Int =>
      2 * ((x1 ^ 2 - y1 ^ 2) + (x2 ^ 2 - y2 ^ 2) + (x3 ^ 2 - y3 ^ 2) + (x4 ^ 2 - y4 ^ 2))
      - ((x1 + x2 + x3 + x4) ^ 2 - (y1 + y2 + y3 + y4) ^ 2);
    let cIm := fun x1 x2 x3 x4 y1 y2 y3 y4 : Int =>
      4 * (x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4) - 2 * (x1 + x2 + x3 + x4) * (y1 + y2 + y3 + y4);
    let mBil := fun p1 p2 p3 p4 q1 q2 q3 q4 : Int =>
      2 * (p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4) - (p1 + p2 + p3 + p4) * (q1 + q2 + q3 + q4);
    cRe u1 u2 u3 u4' v1 v2 v3 v4' = cRe u1 u2 u3 u4 v1 v2 v3 v4 ∧
    cIm u1 u2 u3 u4' v1 v2 v3 v4' = cIm u1 u2 u3 u4 v1 v2 v3 v4 ∧
    mBil b1 b2 b3 b4' u1 u2 u3 u4' = mBil b1 b2 b3 b4 u1 u2 u3 u4 ∧
    mBil b1 b2 b3 b4' v1 v2 v3 v4' = mBil b1 b2 b3 b4 v1 v2 v3 v4 := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 3** (`soddy_d3_sphere_involution_and_discriminant`):
    Exact 3D Soddy-Gosset sphere packing quadratic form `Q₃`:
    under the integral bowl-of-integers involution `b₅' = b₁+b₂+b₃+b₄ - b₅`,
    (i) `(b₅')' = b₅`; (ii) `Q₃(b₁,b₂,b₃,b₄,b₅') = Q₃(b₁,b₂,b₃,b₄,b₅)`;
    (iii) exact discriminant `2*Q₃ = (2*b₅ - S₄)^2 + 3*(b₁^2+b₂^2+b₃^2+b₄^2) - 6*∑_{i<j} b_i*b_j`. -/
theorem soddy_d3_sphere_involution_and_discriminant (b1 b2 b3 b4 b5 : Int) :
    let S4 := b1 + b2 + b3 + b4;
    let b5' := S4 - b5;
    S4 - b5' = b5 ∧
    soddyQ3 b1 b2 b3 b4 b5' = soddyQ3 b1 b2 b3 b4 b5 ∧
    2 * soddyQ3 b1 b2 b3 b4 b5
      = (2 * b5 - S4) ^ 2 + 3 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2)
        - 6 * (b1 * b2 + b1 * b3 + b1 * b4 + b2 * b3 + b2 * b4 + b3 * b4) := by
  dsimp only [soddyQ3]
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 4** (`all_d_soddy_gosset_cleared_involution`):
    Universal all-dimension (`d : Int`), all-size (`N : Nat`) Soddy-Gosset quadratic form
    invariance under the cleared rational Vieta involution `b_*' = (2*S - (d-1)*b_*) / (d-1)`:
    writing `S = ∑_{i=1}^N b_i`, `S₂ = ∑_{i=1}^N b_i^2`, and `b_*_num = 2*S - (d-1)*b_*`,
    `d*((d-1)^2*S₂ + b_*_num^2) - ((d-1)*S + b_*_num)^2 = (d-1)^2 * (d*(S₂ + b_*^2) - (S + b_*)^2)`. -/
theorem all_d_soddy_gosset_cleared_involution (b : Nat → Int) (bn d : Int) (N : Nat) :
    let S := sum1 b N;
    let S2 := sum1 (fun i => b i ^ 2) N;
    let bnp := 2 * S - (d - 1) * bn;
    d * ((d - 1) ^ 2 * S2 + bnp ^ 2) - ((d - 1) * S + bnp) ^ 2
      = (d - 1) ^ 2 * (d * (S2 + bn ^ 2) - (S + bn) ^ 2) := by
  dsimp only
  grind

/-- **Theorem 5** (`apollonian_fundamental_mod12_mod24_obstruction`):
    Exact parity and closed mod-12 / mod-24 congruence obstruction for the fundamental integral
    Apollonian gasket `(-1, 2, 2, 3)`:
    (i) Any integer solution of `Q₂(a,b,c,d) = 0` has even sum `(a + b + c + d) % 2 = 0`;
    (ii) `isApollonianFundState (-1) 2 2 3` holds;
    (iii) `isApollonianFundState` is closed under all four Apollonian generators `S₁, S₂, S₃, S₄`;
    (iv) Every bend `x` in any state satisfying `isApollonianFundState` obeys
         `x % 12 ∈ {2, 3, 6, 11}` (and hence `x % 24 ∈ {2, 3, 6, 11, 14, 15, 18, 23}`),
         unconditionally ruling out 8 of 12 residue classes mod 12 (16 of 24 mod 24). -/
theorem apollonian_fundamental_mod12_mod24_obstruction (a b c d : Int) :
    (descartesQ2 a b c d = 0 → (a + b + c + d) % 2 = 0) ∧
    isApollonianFundState (-1) 2 2 3 ∧
    (isApollonianFundState a b c d →
      isApollonianFundState (2 * (b + c + d) - a) b c d ∧
      isApollonianFundState a (2 * (a + c + d) - b) c d ∧
      isApollonianFundState a b (2 * (a + b + d) - c) d ∧
      isApollonianFundState a b c (2 * (a + b + c) - d) ∧
      (a % 12 = 2 ∨ a % 12 = 3 ∨ a % 12 = 6 ∨ a % 12 = 11) ∧
      (b % 12 = 2 ∨ b % 12 = 3 ∨ b % 12 = 6 ∨ b % 12 = 11) ∧
      (c % 12 = 2 ∨ c % 12 = 3 ∨ c % 12 = 6 ∨ c % 12 = 11) ∧
      (d % 12 = 2 ∨ d % 12 = 3 ∨ d % 12 = 6 ∨ d % 12 = 11)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    dsimp only [descartesQ2] at hq
    have hsq : (a + b + c + d) ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by omega
    by_cases hev : (a + b + c + d) % 2 = 0
    · exact hev
    · have hodd : (a + b + c + d) % 2 = 1 := by omega
      have hrep : a + b + c + d = 2 * ((a + b + c + d) / 2) + 1 := by omega
      have hsq2 : (a + b + c + d) ^ 2 = 2 * (2 * ((a + b + c + d) / 2) ^ 2 + 2 * ((a + b + c + d) / 2)) + 1 := by
        rw [hrep]; grind
      omega
  · dsimp only [isApollonianFundState]; omega
  · intro hst
    have hstep4 : ∀ x y z w : Int,
        (x % 4 = 2 ∨ x % 4 = 3) ∧ (y % 4 = 2 ∨ y % 4 = 3) ∧ (z % 4 = 2 ∨ z % 4 = 3) ∧ (w % 4 = 2 ∨ w % 4 = 3) ∧
        x % 4 + y % 4 + z % 4 + w % 4 = 10 →
        ((2 * (y + z + w) - x) % 4 = 2 ∨ (2 * (y + z + w) - x) % 4 = 3) ∧
        (2 * (y + z + w) - x) % 4 + y % 4 + z % 4 + w % 4 = 10 := by
      intro x y z w h
      have hx : x % 4 = 2 ∨ x % 4 = 3 := h.1
      have hy : y % 4 = 2 ∨ y % 4 = 3 := h.2.1
      have hz : z % 4 = 2 ∨ z % 4 = 3 := h.2.2.1
      have hw : w % 4 = 2 ∨ w % 4 = 3 := h.2.2.2.1
      have hs : x % 4 + y % 4 + z % 4 + w % 4 = 10 := h.2.2.2.2
      omega
    have hstep3 : ∀ x y z w : Int,
        (x % 3 = 0 ∨ x % 3 = 2) ∧ (y % 3 = 0 ∨ y % 3 = 2) ∧ (z % 3 = 0 ∨ z % 3 = 2) ∧ (w % 3 = 0 ∨ w % 3 = 2) ∧
        (x % 3 + y % 3 + z % 3 + w % 3 = 4 ∨ x % 3 + y % 3 + z % 3 + w % 3 = 6) →
        ((2 * (y + z + w) - x) % 3 = 0 ∨ (2 * (y + z + w) - x) % 3 = 2) ∧
        ((2 * (y + z + w) - x) % 3 + y % 3 + z % 3 + w % 3 = 4 ∨
         (2 * (y + z + w) - x) % 3 + y % 3 + z % 3 + w % 3 = 6) := by
      intro x y z w h
      have hx : x % 3 = 0 ∨ x % 3 = 2 := h.1
      have hy : y % 3 = 0 ∨ y % 3 = 2 := h.2.1
      have hz : z % 3 = 0 ∨ z % 3 = 2 := h.2.2.1
      have hw : w % 3 = 0 ∨ w % 3 = 2 := h.2.2.2.1
      have hs : x % 3 + y % 3 + z % 3 + w % 3 = 4 ∨ x % 3 + y % 3 + z % 3 + w % 3 = 6 := h.2.2.2.2
      omega
    have hmod12 : ∀ x : Int, (x % 4 = 2 ∨ x % 4 = 3) → (x % 3 = 0 ∨ x % 3 = 2) →
        x % 12 = 2 ∨ x % 12 = 3 ∨ x % 12 = 6 ∨ x % 12 = 11 := by
      intro x h4 h3; omega
    have hperm_eq : ∀ p q r s K : Int, p + q + r + s = K → q + p + r + s = K ∧ r + p + q + s = K ∧ s + p + q + r = K := by
      intro p q r s K h; exact ⟨by omega, by omega, by omega⟩
    have hperm_or : ∀ p q r s : Int, (p + q + r + s = 4 ∨ p + q + r + s = 6) →
        (q + p + r + s = 4 ∨ q + p + r + s = 6) ∧
        (r + p + q + s = 4 ∨ r + p + q + s = 6) ∧
        (s + p + q + r = 4 ∨ s + p + q + r = 6) := by
      intro p q r s h; rcases h with h4 | h6
      · exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
      · exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    dsimp only [isApollonianFundState] at hst ⊢
    rcases hst with ⟨ha4, hb4, hc4, hd4, hs4, ha3, hb3, hc3, hd3, hs3⟩
    have p4 := hperm_eq (a % 4) (b % 4) (c % 4) (d % 4) 10 hs4
    have p3 := hperm_or (a % 3) (b % 3) (c % 3) (d % 3) hs3
    have s1_4 := hstep4 a b c d ⟨ha4, hb4, hc4, hd4, hs4⟩
    have s1_3 := hstep3 a b c d ⟨ha3, hb3, hc3, hd3, hs3⟩
    have s2_4 := hstep4 b a c d ⟨hb4, ha4, hc4, hd4, p4.1⟩
    have s2_3 := hstep3 b a c d ⟨hb3, ha3, hc3, hd3, p3.1⟩
    have s3_4 := hstep4 c a b d ⟨hc4, ha4, hb4, hd4, p4.2.1⟩
    have s3_3 := hstep3 c a b d ⟨hc3, ha3, hb3, hd3, p3.2.1⟩
    have s4_4 := hstep4 d a b c ⟨hd4, ha4, hb4, hc4, p4.2.2⟩
    have s4_3 := hstep3 d a b c ⟨hd3, ha3, hb3, hc3, p3.2.2⟩
    refine ⟨⟨s1_4.1, hb4, hc4, hd4, s1_4.2, s1_3.1, hb3, hc3, hd3, s1_3.2⟩,
            ⟨ha4, s2_4.1, hc4, hd4, (hperm_eq _ _ _ _ 10 s2_4.2).1, ha3, s2_3.1, hc3, hd3, (hperm_or _ _ _ _ s2_3.2).1⟩,
            ⟨ha4, hb4, s3_4.1, hd4, (hperm_eq _ _ _ _ 10 (hperm_eq _ _ _ _ 10 s3_4.2).2.1).2.1, ha3, hb3, s3_3.1, hd3, (hperm_or _ _ _ _ (hperm_or _ _ _ _ s3_3.2).2.1).2.1⟩,
            ⟨ha4, hb4, hc4, s4_4.1, (hperm_eq _ _ _ _ 10 (hperm_eq _ _ _ _ 10 (hperm_eq _ _ _ _ 10 s4_4.2).2.2).2.2).2.2, ha3, hb3, hc3, s4_3.1, (hperm_or _ _ _ _ (hperm_or _ _ _ _ (hperm_or _ _ _ _ s4_3.2).2.2).2.2).2.2⟩,
            hmod12 a ha4 ha3, hmod12 b hb4 hb3, hmod12 c hc4 hc3, hmod12 d hd4 hd3⟩

/-- **Theorem 6** (`apollonian_o31_matrix_isometry_and_coxeter_gram`):
    (i) Exact `O(Q_D; Z)` matrix and bilinear isometry for the Descartes quadratic matrix
        `Q_D = 2*I₄ - J₄`: `Q_D^2 = 4*I₄` on every 4-vector `v`, and all four Apollonian
        generators `S₁, S₂, S₃, S₄` preserve BOTH the quadratic form `descartesQ2` AND the
        full symmetric bilinear form `B_QD(u, v) = uᵀ Q_D v = 2*⟨u, v⟩ - (∑u)(∑v)` for all
        `u, v ∈ Z⁴` (certifying `S_kᵀ Q_D S_k = Q_D` directly without polarization);
    (ii) Universal all-`N` Coxeter-Wilker Gram operator inverse: for `N : Nat` and any `x : Nat → Int`,
         defining `(G x)_i = 2*x_i - ∑_{j=1}^N x_j` and `(G_adj y)_i = (N-2)*y_i - ∑_{j=1}^N y_j`,
         both compositions `(G_adj (G x))_i` and `(G (G_adj x))_i` equal `2*(N-2)*x_i` identically. -/
theorem apollonian_o31_matrix_isometry_and_coxeter_gram
    (u1 u2 u3 u4 v1 v2 v3 v4 : Int) (x : Nat → Int) (N i : Nat) :
    let qv1 := v1 - v2 - v3 - v4;
    let qv2 := -v1 + v2 - v3 - v4;
    let qv3 := -v1 - v2 + v3 - v4;
    let qv4 := -v1 - v2 - v3 + v4;
    let bQD := fun a1 a2 a3 a4 b1 b2 b3 b4 : Int =>
      2 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) - (a1 + a2 + a3 + a4) * (b1 + b2 + b3 + b4);
    (qv1 - qv2 - qv3 - qv4 = 4 * v1 ∧
     -qv1 + qv2 - qv3 - qv4 = 4 * v2 ∧
     -qv1 - qv2 + qv3 - qv4 = 4 * v3 ∧
     -qv1 - qv2 - qv3 + qv4 = 4 * v4) ∧
    (bQD (2 * (u2 + u3 + u4) - u1) u2 u3 u4 (2 * (v2 + v3 + v4) - v1) v2 v3 v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 (2 * (u1 + u3 + u4) - u2) u3 u4 v1 (2 * (v1 + v3 + v4) - v2) v3 v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 u2 (2 * (u1 + u2 + u4) - u3) u4 v1 v2 (2 * (v1 + v2 + v4) - v3) v4 = bQD u1 u2 u3 u4 v1 v2 v3 v4 ∧
     bQD u1 u2 u3 (2 * (u1 + u2 + u3) - u4) v1 v2 v3 (2 * (v1 + v2 + v3) - v4) = bQD u1 u2 u3 u4 v1 v2 v3 v4) ∧
    (descartesQ2 (2 * (v2 + v3 + v4) - v1) v2 v3 v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 (2 * (v1 + v3 + v4) - v2) v3 v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 v2 (2 * (v1 + v2 + v4) - v3) v4 = descartesQ2 v1 v2 v3 v4 ∧
     descartesQ2 v1 v2 v3 (2 * (v1 + v2 + v3) - v4) = descartesQ2 v1 v2 v3 v4) ∧
    (let G := fun (u : Nat → Int) (k : Nat) => 2 * u k - sum1 u N;
     let Gadj := fun (u : Nat → Int) (k : Nat) => ((N : Int) - 2) * u k - sum1 u N;
     Gadj (G x) i = 2 * ((N : Int) - 2) * x i ∧
     G (Gadj x) i = 2 * ((N : Int) - 2) * x i) := by
  dsimp only [descartesQ2]
  have hsum_lin : ∀ (α β : Int) (u : Nat → Int) (m : Nat),
      sum1 (fun k => α * u k - β) m = α * sum1 u m - (m : Int) * β := by
    intro α β u m
    induction m with
    | zero => simp [sum1]
    | succ r ihr =>
      rw [sum1, sum1, ihr]
      have hc : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [hc]; grind
  refine ⟨⟨by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind⟩, ?_⟩
  have h1 := hsum_lin 2 (sum1 x N) x N
  have h2 := hsum_lin ((N : Int) - 2) (sum1 x N) x N
  constructor
  · rw [h1]; grind
  · rw [h2]; grind

-- ============================================================================
-- SECTION 3: Darboux-Lie Polyspherical Cones O(d+1,1) & O(d+1,2),
-- All-d Sphere Inversion, Mobius Cross-Ratio, and Apollonius Pencil (Theorems 7-11)
-- ============================================================================

/-- **Theorem 7** (`all_d_darboux_polyspherical_inversive_distance`):
    Universal all-dimension `d : Nat` Darboux polyspherical Minkowski isometry (`O(d+1, 1)`):
    mapping a sphere `(c, r)` to cleared Darboux coordinates `(t₀, t₁, 2c) = (1 - ‖c‖^2 + r^2, 1 + ‖c‖^2 - r^2, 2c)`
    with quadratic form `L(t₀, t₁, x) = t₀^2 + ‖x‖^2 - t₁^2` and bilinear form
    `B_L = t₀₁*t₀₂ + 4*⟨c₁, c₂⟩ - t₁₁*t₁₂`:
    (i) `L(v₁) = 4*r₁^2`;
    (ii) `B_L(v₁, v₂) = 2*(r₁^2 + r₂^2 - ‖c₁ - c₂‖^2)`;
    (iii) exact biconditionals for external tangency (`B_L = -4*r₁*r₂`), internal tangency
          (`B_L = 4*r₁*r₂`), and orthogonality (`B_L = 0`). -/
theorem all_d_darboux_polyspherical_inversive_distance
    (c1 c2 : Nat → Int) (r1 r2 : Int) (d : Nat) :
    let n1 := sum1 (fun i => c1 i ^ 2) d;
    let n2 := sum1 (fun i => c2 i ^ 2) d;
    let dot12 := sum1 (fun i => c1 i * c2 i) d;
    let dist2 := sum1 (fun i => (c1 i - c2 i) ^ 2) d;
    let t01 := 1 - n1 + r1 ^ 2;
    let t11 := 1 + n1 - r1 ^ 2;
    let t02 := 1 - n2 + r2 ^ 2;
    let t12 := 1 + n2 - r2 ^ 2;
    let L1 := t01 ^ 2 + 4 * n1 - t11 ^ 2;
    let BL := t01 * t02 + 4 * dot12 - t11 * t12;
    L1 = 4 * r1 ^ 2 ∧
    BL = 2 * (r1 ^ 2 + r2 ^ 2 - dist2) ∧
    (BL = -4 * r1 * r2 ↔ dist2 = (r1 + r2) ^ 2) ∧
    (BL = 4 * r1 * r2 ↔ dist2 = (r1 - r2) ^ 2) ∧
    (BL = 0 ↔ dist2 = r1 ^ 2 + r2 ^ 2) := by
  dsimp only
  have hdist : ∀ m : Nat,
      sum1 (fun i => (c1 i - c2 i) ^ 2) m
        = sum1 (fun i => c1 i ^ 2) m - 2 * sum1 (fun i => c1 i * c2 i) m + sum1 (fun i => c2 i ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
  have hd := hdist d
  have hBL : (1 - sum1 (fun i => c1 i ^ 2) d + r1 ^ 2) * (1 - sum1 (fun i => c2 i ^ 2) d + r2 ^ 2)
        + 4 * sum1 (fun i => c1 i * c2 i) d
        - (1 + sum1 (fun i => c1 i ^ 2) d - r1 ^ 2) * (1 + sum1 (fun i => c2 i ^ 2) d - r2 ^ 2)
      = 2 * (r1 ^ 2 + r2 ^ 2 - sum1 (fun i => (c1 i - c2 i) ^ 2) d) := by
    rw [hd]; grind
  refine ⟨by grind, hBL, ?_, ?_, ?_⟩
  · rw [hBL]; constructor <;> intro h <;> grind
  · rw [hBL]; constructor <;> intro h <;> grind
  · rw [hBL]; constructor <;> intro h <;> omega

/-- **Theorem 8** (`all_d_lie_sphere_oriented_contact_null_cone`):
    Universal all-dimension `d : Nat` Lie sphere geometry (`O(d+1, 2)`):
    appending the signed radius coordinate `2*r` places every oriented sphere on the Lie null
    quadric `t₀^2 + 4*‖c‖^2 - t₁^2 - (2*r)^2 = 0`, with Lie bilinear form
    `B_Lie = B_L - 4*r₁*r₂ = 2*((r₁ - r₂)^2 - ‖c₁ - c₂‖^2)` vanishing iff oriented contact holds. -/
theorem all_d_lie_sphere_oriented_contact_null_cone
    (c1 c2 : Nat → Int) (r1 r2 : Int) (d : Nat) :
    let n1 := sum1 (fun i => c1 i ^ 2) d;
    let n2 := sum1 (fun i => c2 i ^ 2) d;
    let dot12 := sum1 (fun i => c1 i * c2 i) d;
    let dist2 := sum1 (fun i => (c1 i - c2 i) ^ 2) d;
    let t01 := 1 - n1 + r1 ^ 2;
    let t11 := 1 + n1 - r1 ^ 2;
    let t02 := 1 - n2 + r2 ^ 2;
    let t12 := 1 + n2 - r2 ^ 2;
    let BLie := t01 * t02 + 4 * dot12 - t11 * t12 - (2 * r1) * (2 * r2);
    t01 ^ 2 + 4 * n1 - t11 ^ 2 - (2 * r1) ^ 2 = 0 ∧
    BLie = 2 * ((r1 - r2) ^ 2 - dist2) ∧
    (BLie = 0 ↔ dist2 = (r1 - r2) ^ 2) := by
  dsimp only
  have h7 := all_d_darboux_polyspherical_inversive_distance c1 c2 r1 r2 d
  have hBLie : (1 - sum1 (fun i => c1 i ^ 2) d + r1 ^ 2) * (1 - sum1 (fun i => c2 i ^ 2) d + r2 ^ 2)
        + 4 * sum1 (fun i => c1 i * c2 i) d
        - (1 + sum1 (fun i => c1 i ^ 2) d - r1 ^ 2) * (1 + sum1 (fun i => c2 i ^ 2) d - r2 ^ 2)
        - 2 * r1 * (2 * r2)
      = 2 * ((r1 - r2) ^ 2 - sum1 (fun i => (c1 i - c2 i) ^ 2) d) := by
    have h := h7.2.1; grind
  refine ⟨by have h := h7.1; grind, hBLie, ?_⟩
  rw [hBLie]; constructor <;> intro h <;> omega

/-- **Theorem 9** (`all_d_sphere_inversion_distance_and_cross_ratio`):
    Universal all-dimension `d : Nat` sphere inversion distance law (cleared of `‖x‖^2*‖y‖^2`):
    for `x* = (R^2/‖x‖^2)*x`, `y* = (R^2/‖y‖^2)*y`,
    `∑_{i=1}^d (R^2*‖y‖^2*x_i - R^2*‖x‖^2*y_i)^2 = R^4 * ‖x‖^2 * ‖y‖^2 * ‖x - y‖^2`,
    certifying exact invariance of the squared absolute cross-ratio in every dimension `d`. -/
theorem all_d_sphere_inversion_distance_and_cross_ratio
    (x y : Nat → Int) (R : Int) (d : Nat) :
    let nx := sum1 (fun i => x i ^ 2) d;
    let ny := sum1 (fun i => y i ^ 2) d;
    sum1 (fun i => (R ^ 2 * ny * x i - R ^ 2 * nx * y i) ^ 2) d
      = R ^ 4 * nx * ny * sum1 (fun i => (x i - y i) ^ 2) d := by
  dsimp only
  have hexp : ∀ (A B : Int) (m : Nat),
      sum1 (fun i => (A * x i - B * y i) ^ 2) m
        = A ^ 2 * sum1 (fun i => x i ^ 2) m - 2 * A * B * sum1 (fun i => x i * y i) m
          + B ^ 2 * sum1 (fun i => y i ^ 2) m := by
    intro A B m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1, ihr]; grind
  have h1 := hexp (R ^ 2 * sum1 (fun i => y i ^ 2) d) (R ^ 2 * sum1 (fun i => x i ^ 2) d) d
  have h2 := hexp 1 1 d
  have h2' : sum1 (fun i => (x i - y i) ^ 2) d
      = sum1 (fun i => x i ^ 2) d - 2 * sum1 (fun i => x i * y i) d + sum1 (fun i => y i ^ 2) d := by
    have hcongr : ∀ m : Nat, sum1 (fun i => (1 * x i - 1 * y i) ^ 2) m = sum1 (fun i => (x i - y i) ^ 2) m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr => rw [sum1, sum1, ihr]; grind
    rw [← hcongr d, h2]; grind
  rw [h1, h2']; grind

/-- **Theorem 10** (`mobius_complex_cross_ratio_invariance`):
    Exact complex polynomial proof of Mobius cross-ratio invariance over `Z[i]`:
    for `f(z) = (α*z + β)/(γ*z + δ)` with determinant `Δ = α*δ - β*γ`,
    (i) the cleared difference `(α*z₁+β)*(γ*z₂+δ) - (α*z₂+β)*(γ*z₁+δ) = Δ*(z₁ - z₂)`;
    (ii) both the cleared cross-ratio numerator and denominator scale identically by `Δ^2`. -/
theorem mobius_complex_cross_ratio_invariance
    (α β γ δ z1 z2 z3 z4 : Int × Int) :
    let Δ := csub (cmul α δ) (cmul β γ);
    let mdiff := fun u v : Int × Int =>
      csub (cmul (cadd (cmul α u) β) (cadd (cmul γ v) δ))
           (cmul (cadd (cmul α v) β) (cadd (cmul γ u) δ));
    mdiff z1 z2 = cmul Δ (csub z1 z2) ∧
    cmul (mdiff z1 z3) (mdiff z2 z4) = cmul (cmul Δ Δ) (cmul (csub z1 z3) (csub z2 z4)) ∧
    cmul (mdiff z1 z4) (mdiff z2 z3) = cmul (cmul Δ Δ) (cmul (csub z1 z4) (csub z2 z3)) := by
  dsimp only
  have hdiff : ∀ (u v : Int × Int),
      csub (cmul (cadd (cmul α u) β) (cadd (cmul γ v) δ))
           (cmul (cadd (cmul α v) β) (cadd (cmul γ u) δ))
      = cmul (csub (cmul α δ) (cmul β γ)) (csub u v) := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩
    rcases α with ⟨ar, ai⟩; rcases β with ⟨br, bi⟩; rcases γ with ⟨cr, ci⟩; rcases δ with ⟨dr, di⟩
    dsimp only [cadd, csub, cmul]
    exact Prod.ext (by grind) (by grind)
  have hmul_sq : ∀ (D p q : Int × Int),
      cmul (cmul D p) (cmul D q) = cmul (cmul D D) (cmul p q) := by
    rintro ⟨d1, d2⟩ ⟨p1, p2⟩ ⟨q1, q2⟩
    dsimp only [cmul]
    exact Prod.ext (by grind) (by grind)
  refine ⟨hdiff z1 z2, ?_, ?_⟩
  · rw [hdiff z1 z3, hdiff z2 z4, hmul_sq]
  · rw [hdiff z1 z4, hdiff z2 z3, hmul_sq]

/-- **Theorem 11** (`all_d_apollonius_orthogonal_circle_pencil`):
    Universal all-dimension `d : Nat` Apollonius orthogonal sphere pencil identity:
    the cleared orthogonality deficit between the Apollonius sphere `‖P - A‖^2 = k^2*‖P - B‖^2`
    (center `(A - k^2*B)/(1 - k^2)`, radius² `k^2*‖A - B‖^2/(1 - k^2)^2`) and any sphere centered
    at `C₀` through `A` equals `-k^2*(1 - k^2)*(‖C₀ - B‖^2 - ‖C₀ - A‖^2)`, vanishing identically
    for every sphere passing through both `A` and `B` (`‖C₀ - A‖^2 = ‖C₀ - B‖^2`). -/
theorem all_d_apollonius_orthogonal_circle_pencil
    (A B C0 : Nat → Int) (k : Int) (d : Nat) :
    let dAB := sum1 (fun i => (A i - B i) ^ 2) d;
    let dCA := sum1 (fun i => (C0 i - A i) ^ 2) d;
    let dCB := sum1 (fun i => (C0 i - B i) ^ 2) d;
    let orth := sum1 (fun i => ((A i - k ^ 2 * B i) - (1 - k ^ 2) * C0 i) ^ 2) d
        - k ^ 2 * dAB - (1 - k ^ 2) ^ 2 * dCA;
    orth = -k ^ 2 * (1 - k ^ 2) * (dCB - dCA) ∧
    (dCA = dCB → orth = 0) := by
  dsimp only
  have hid : ∀ m : Nat,
      sum1 (fun i => ((A i - k ^ 2 * B i) - (1 - k ^ 2) * C0 i) ^ 2) m
        - k ^ 2 * sum1 (fun i => (A i - B i) ^ 2) m
        - (1 - k ^ 2) ^ 2 * sum1 (fun i => (C0 i - A i) ^ 2) m
      = -k ^ 2 * (1 - k ^ 2) * (sum1 (fun i => (C0 i - B i) ^ 2) m - sum1 (fun i => (C0 i - A i) ^ 2) m) := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ r ihr => rw [sum1, sum1, sum1, sum1]; grind
  refine ⟨hid d, ?_⟩
  intro heq; rw [hid d, heq]; grind

-- ============================================================================
-- SECTION 4: Ptolemy's Inequality, Concyclic Determinant, Casey's 4-Circle
-- Theorem, and Miquel's 4-Circle Theorem (Theorems 12-16)
-- ============================================================================

/-- **Theorem 12** (`complex_ptolemy_euler_sos_and_concyclic_iff`):
    Exact complex Ptolemy-Euler identity and norm-Lagrange SOS:
    setting `u = (z₁-z₂)*(z₃-z₄)`, `v = (z₁-z₄)*(z₂-z₃)`, `w = (z₁-z₃)*(z₂-z₄)` over `Z[i]`,
    (i) `u + v = w`;
    (ii) `|u|^2*|v|^2 - Re(u*conj(v))^2 = Im(u*conj(v))^2 ≥ 0`;
    (iii) `(|w|^2 - |u|^2 - |v|^2)^2 = 4*Re(u*conj(v))^2 ≤ 4*|u|^2*|v|^2`, with equality
          `(|w|^2 - |u|^2 - |v|^2)^2 = 4*|u|^2*|v|^2` iff `Im(u*conj(v)) = 0` (concyclic/collinear),
          and `|w|^2 - |u|^2 - |v|^2 = 2*Re(u*conj(v)) ≥ 0` iff `Re(u*conj(v)) ≥ 0` (cyclic order). -/
theorem complex_ptolemy_euler_sos_and_concyclic_iff (z1 z2 z3 z4 : Int × Int) :
    let u := cmul (csub z1 z2) (csub z3 z4);
    let v := cmul (csub z1 z4) (csub z2 z3);
    let w := cmul (csub z1 z3) (csub z2 z4);
    let uv := cmul u (cconj v);
    cadd u v = w ∧
    cnorm2 u * cnorm2 v - uv.1 ^ 2 = uv.2 ^ 2 ∧
    uv.1 ^ 2 ≤ cnorm2 u * cnorm2 v ∧
    cnorm2 w - cnorm2 u - cnorm2 v = 2 * uv.1 ∧
    ((cnorm2 w - cnorm2 u - cnorm2 v) ^ 2 = 4 * cnorm2 u * cnorm2 v ↔ uv.2 = 0) := by
  dsimp only
  have hpe : cadd (cmul (csub z1 z2) (csub z3 z4)) (cmul (csub z1 z4) (csub z2 z3))
      = cmul (csub z1 z3) (csub z2 z4) := by
    rcases z1 with ⟨x1, y1⟩; rcases z2 with ⟨x2, y2⟩; rcases z3 with ⟨x3, y3⟩; rcases z4 with ⟨x4, y4⟩
    dsimp only [cadd, csub, cmul]
    exact Prod.ext (by grind) (by grind)
  have hgen : ∀ (u v : Int × Int),
      cnorm2 u * cnorm2 v - (cmul u (cconj v)).1 ^ 2 = (cmul u (cconj v)).2 ^ 2 ∧
      (cmul u (cconj v)).1 ^ 2 ≤ cnorm2 u * cnorm2 v ∧
      cnorm2 (cadd u v) - cnorm2 u - cnorm2 v = 2 * (cmul u (cconj v)).1 ∧
      ((cnorm2 (cadd u v) - cnorm2 u - cnorm2 v) ^ 2 = 4 * cnorm2 u * cnorm2 v ↔ (cmul u (cconj v)).2 = 0) := by
    rintro ⟨ur, ui⟩ ⟨vr, vi⟩
    dsimp only [cadd, cmul, cconj, cnorm2]
    have hlag : (ur ^ 2 + ui ^ 2) * (vr ^ 2 + vi ^ 2) - (ur * vr - ui * -vi) ^ 2 = (ur * -vi + ui * vr) ^ 2 := by grind
    have hsq_nn := sq_nonneg_int (ur * -vi + ui * vr)
    have hdiff : ((ur + vr) ^ 2 + (ui + vi) ^ 2) - (ur ^ 2 + ui ^ 2) - (vr ^ 2 + vi ^ 2) = 2 * (ur * vr - ui * -vi) := by grind
    have h4 : (2 * (ur * vr - ui * -vi)) ^ 2 - 4 * (ur ^ 2 + ui ^ 2) * (vr ^ 2 + vi ^ 2)
        = -4 * (ur * -vi + ui * vr) ^ 2 := by grind
    refine ⟨hlag, by omega, hdiff, ?_⟩
    rw [hdiff]
    constructor
    · intro heq; exact sq_eq_zero_int (by omega)
    · intro hz; rw [hz] at h4; grind
  have hg := hgen (cmul (csub z1 z2) (csub z3 z4)) (cmul (csub z1 z4) (csub z2 z3))
  rw [hpe] at hg
  exact ⟨hpe, hg⟩

/-- **Theorem 13** (`concyclic_four_by_four_det_equals_im_cross_ratio`):
    Exact algebraic identity equating the 4×4 paraboloid-lifting concyclicity determinant
    `det [x_k^2 + y_k^2, x_k, y_k, 1]_{k=1}^4` to `Im((z₁ - z₂)*(z₃ - z₄)*conj((z₁ - z₄)*(z₂ - z₃)))`,
    proving that the 4×4 lifting determinant vanishes iff the complex cross-ratio is real. -/
theorem concyclic_four_by_four_det_equals_im_cross_ratio (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let u := cmul (csub (x1, y1) (x2, y2)) (csub (x3, y3) (x4, y4));
    let v := cmul (csub (x1, y1) (x4, y4)) (csub (x2, y2) (x3, y3));
    det4 (x1 ^ 2 + y1 ^ 2) x1 y1 1
         (x2 ^ 2 + y2 ^ 2) x2 y2 1
         (x3 ^ 2 + y3 ^ 2) x3 y3 1
         (x4 ^ 2 + y4 ^ 2) x4 y4 1
      = (cmul u (cconj v)).2 := by
  dsimp only [det4, det3, cmul, csub, cconj]
  grind

/-- **Theorem 14** (`casey_four_by_four_tangent_determinant_heron_factorization`):
    Exact 4×4 symmetric Casey (1866) determinant Heron factorization:
    for `T_{ij} = t_{ij}^2` (`T_{ii} = 0`) and `a = t₁₂*t₃₄`, `b = t₁₃*t₂₄`, `c = t₁₄*t₂₃`,
    `det(T) = -(a + b + c)*(-a + b + c)*(a - b + c)*(a + b - c)`,
    certifying that `det(T) = 0` iff one of the four signed Casey combinations vanishes. -/
theorem casey_four_by_four_tangent_determinant_heron_factorization
    (t12 t13 t14 t23 t24 t34 : Int) :
    let a := t12 * t34;
    let b := t13 * t24;
    let c := t14 * t23;
    det4 0 (t12 ^ 2) (t13 ^ 2) (t14 ^ 2)
         (t12 ^ 2) 0 (t23 ^ 2) (t24 ^ 2)
         (t13 ^ 2) (t23 ^ 2) 0 (t34 ^ 2)
         (t14 ^ 2) (t24 ^ 2) (t34 ^ 2) 0
      = -(a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  dsimp only [det4, det3]
  grind

/-- **Theorem 15** (`casey_rational_stereographic_tangent_theorem`):
    Exact rational-stereographic proof of Casey's (1866) Generalized Ptolemy Theorem:
    for circles of radii `r_k` internally tangent to a circle `(0, 0; R)` at stereographic points
    `R*(1 - s_k^2, 2*s_k)/(1 + s_k^2)`,
    (i) the cleared squared external tangent length factors completely by vertex as
        `4*(1 + s₁^2)*(1 + s₂^2)*(R - r₁)*(R - r₂)*(s₁ - s₂)^2`;
    (ii) Euler's 1D identity `(s₂ - s₁)*(s₄ - s₃) + (s₄ - s₁)*(s₃ - s₂) = (s₃ - s₁)*(s₄ - s₂)`
         immediately certifies Casey's equation `t₁₂*t₃₄ + t₁₄*t₂₃ = t₁₃*t₂₄` along `s₁ ≤ s₂ ≤ s₃ ≤ s₄`. -/
theorem casey_rational_stereographic_tangent_theorem (R r1 r2 s1 s2 s3 s4 : Int) :
    let d1 := 1 + s1 ^ 2;
    let d2 := 1 + s2 ^ 2;
    let cx1 := (R - r1) * (1 - s1 ^ 2);
    let cy1 := (R - r1) * (2 * s1);
    let cx2 := (R - r2) * (1 - s2 ^ 2);
    let cy2 := (R - r2) * (2 * s2);
    (d2 * cx1 - d1 * cx2) ^ 2 + (d2 * cy1 - d1 * cy2) ^ 2 - d1 ^ 2 * d2 ^ 2 * (r1 - r2) ^ 2
      = 4 * d1 * d2 * (R - r1) * (R - r2) * (s1 - s2) ^ 2 ∧
    (s2 - s1) * (s4 - s3) + (s4 - s1) * (s3 - s2) = (s3 - s1) * (s4 - s2) := by
  dsimp only
  exact ⟨by grind, by grind⟩

/-- **Theorem 16** (`miquel_four_circle_cross_ratio_product_identity`):
    Exact algebraic core of Miquel's Four-Circle Theorem over `Z[i]`:
    for any eight complex points `A₁..A₄, B₁..B₄`,
    (i) the four mixed-edge products cancel identically:
        `(A₁-B₁)*(B₂-A₂)*(A₃-B₃)*(B₄-A₄) = (A₂-B₂)*(B₃-A₃)*(A₄-B₄)*(B₁-A₁)`;
    (ii) consequently the cleared alternating product of the four circle cross-ratios equals
         the product of the `A`-quadruple and `B`-quadruple cross-ratios, certifying that if
         the four Miquel circles hold and `A₁..A₄` are concyclic then `B₁..B₄` are concyclic. -/
theorem miquel_four_circle_cross_ratio_product_identity
    (A1 A2 A3 A4 B1 B2 B3 B4 : Int × Int) :
    let e1 := csub A1 B1; let e2 := csub B2 A2; let e3 := csub A3 B3; let e4 := csub B4 A4;
    let f1 := csub A2 B2; let f2 := csub B3 A3; let f3 := csub A4 B4; let f4 := csub B1 A1;
    let N1 := cmul e1 e2; let D1 := cmul (csub A1 A2) (csub B2 B1);
    let N2 := cmul f1 f2; let D2 := cmul (csub A2 A3) (csub B3 B2);
    let N3 := cmul e3 e4; let D3 := cmul (csub A3 A4) (csub B4 B3);
    let N4 := cmul f3 f4; let D4 := cmul (csub A4 A1) (csub B1 B4);
    let crAn := cmul (csub A1 A4) (csub A2 A3); let crAd := cmul (csub A1 A2) (csub A3 A4);
    let crBn := cmul (csub B1 B4) (csub B2 B3); let crBd := cmul (csub B1 B2) (csub B3 B4);
    cmul (cmul e1 e2) (cmul e3 e4) = cmul (cmul f1 f2) (cmul f3 f4) ∧
    cmul (cmul (cmul N1 N3) (cmul D2 D4)) (cmul crAd crBd)
      = cmul (cmul (cmul D1 D3) (cmul N2 N4)) (cmul crAn crBn) := by
  have hmul_comm : ∀ x y : Int × Int, cmul x y = cmul y x := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩; dsimp only [cmul]; exact Prod.ext (by grind) (by grind)
  have hmul_assoc : ∀ x y z : Int × Int, cmul (cmul x y) z = cmul x (cmul y z) := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩; dsimp only [cmul]; exact Prod.ext (by grind) (by grind)
  have hmul_lcomm : ∀ x y z : Int × Int, cmul x (cmul y z) = cmul y (cmul x z) := by
    intro x y z; rw [← hmul_assoc, hmul_comm x y, hmul_assoc]
  have hflip2 : ∀ x y u v : Int × Int, cmul (csub x y) (csub u v) = cmul (csub y x) (csub v u) := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨u1, u2⟩ ⟨v1, v2⟩; dsimp only [cmul, csub]; exact Prod.ext (by grind) (by grind)
  dsimp only
  have hcore : cmul (cmul (csub A1 B1) (csub B2 A2)) (cmul (csub A3 B3) (csub B4 A4))
      = cmul (cmul (csub A2 B2) (csub B3 A3)) (cmul (csub A4 B4) (csub B1 A1)) := by
    have h12 : cmul (csub A1 B1) (csub B2 A2) = cmul (csub B1 A1) (csub A2 B2) := hflip2 A1 B1 B2 A2
    have h34 : cmul (csub A3 B3) (csub B4 A4) = cmul (csub B3 A3) (csub A4 B4) := hflip2 A3 B3 B4 A4
    rw [h12, h34]
    have hrearr : ∀ p q r s : Int × Int, cmul (cmul p q) (cmul r s) = cmul (cmul q r) (cmul s p) := by
      intro p q r s
      rw [hmul_assoc, hmul_comm p (cmul q (cmul r s)), hmul_assoc, hmul_assoc, hmul_comm s p, ← hmul_assoc, hmul_comm p s]
    exact hrearr (csub B1 A1) (csub A2 B2) (csub B3 A3) (csub A4 B4)
  refine ⟨hcore, ?_⟩
  have h4pack : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : Int × Int,
      cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul (cmul x2 x7) (cmul (cmul x3 x8) (cmul (cmul x5 x1) (cmul x6 x4))) := by
    intro x1 x2 x3 x4 x5 x6 x7 x8
    -- Flatten both sides to right-associated chains and sort via hmul_lcomm / hmul_comm
    have hL : cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul x1 (cmul x2 (cmul x3 (cmul x4 (cmul x5 (cmul x6 (cmul x7 x8)))))) := by
      simp only [hmul_assoc]
    have hR : cmul (cmul x2 x7) (cmul (cmul x3 x8) (cmul (cmul x5 x1) (cmul x6 x4)))
        = cmul x2 (cmul x7 (cmul x3 (cmul x8 (cmul x5 (cmul x1 (cmul x6 x4)))))) := by
      simp only [hmul_assoc]
    rw [hL, hR]
    -- Move x1 to front on RHS:
    rw [hmul_lcomm x5 x1, hmul_lcomm x8 x1, hmul_lcomm x3 x1, hmul_lcomm x7 x1, hmul_lcomm x2 x1]
    -- x1 matches; now match x2 (already at front!), then move x3 to front of remaining:
    rw [hmul_lcomm x7 x3]
    -- now match x4:
    rw [hmul_comm x6 x4, hmul_lcomm x5 x4, hmul_lcomm x8 x4, hmul_lcomm x7 x4]
    -- now match x5:
    rw [hmul_lcomm x8 x5, hmul_lcomm x7 x5]
    -- now match x6:
    rw [hmul_comm x8 x6, hmul_lcomm x7 x6]
  have h4packR : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : Int × Int,
      cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul (cmul x8 x2) (cmul (cmul x5 x4) (cmul (cmul x1 x6) (cmul x3 x7))) := by
    intro x1 x2 x3 x4 x5 x6 x7 x8
    have hL : cmul (cmul (cmul x1 x2) (cmul x3 x4)) (cmul (cmul x5 x6) (cmul x7 x8))
        = cmul x1 (cmul x2 (cmul x3 (cmul x4 (cmul x5 (cmul x6 (cmul x7 x8)))))) := by
      simp only [hmul_assoc]
    have hR : cmul (cmul x8 x2) (cmul (cmul x5 x4) (cmul (cmul x1 x6) (cmul x3 x7)))
        = cmul x8 (cmul x2 (cmul x5 (cmul x4 (cmul x1 (cmul x6 (cmul x3 x7)))))) := by
      simp only [hmul_assoc]
    rw [hL, hR]
    rw [hmul_lcomm x4 x1, hmul_lcomm x5 x1, hmul_lcomm x2 x1, hmul_lcomm x8 x1]
    rw [hmul_lcomm x8 x2]
    rw [hmul_lcomm x6 x3, hmul_lcomm x4 x3, hmul_lcomm x5 x3, hmul_lcomm x8 x3]
    rw [hmul_lcomm x5 x4, hmul_lcomm x8 x4]
    rw [hmul_lcomm x8 x5]
    rw [hmul_lcomm x8 x6]
    rw [hmul_comm x8 x7]
  have hD : cmul (cmul (cmul (csub A2 A3) (csub B3 B2)) (cmul (csub A4 A1) (csub B1 B4)))
                 (cmul (cmul (csub A1 A2) (csub A3 A4)) (cmul (csub B1 B2) (csub B3 B4)))
      = cmul (cmul (cmul (csub A1 A2) (csub B2 B1)) (cmul (csub A3 A4) (csub B4 B3)))
             (cmul (cmul (csub A1 A4) (csub A2 A3)) (cmul (csub B1 B4) (csub B2 B3))) := by
    rw [h4pack, h4packR]
    rw [hflip2 B3 B2 B1 B2, hflip2 A4 A1 B3 B4]
  rw [hmul_assoc (cmul (cmul (csub A1 B1) (csub B2 A2)) (cmul (csub A3 B3) (csub B4 A4))),
      hmul_comm (cmul (cmul (csub A1 A2) (csub B2 B1)) (cmul (csub A3 A4) (csub B4 B3)))
                (cmul (cmul (csub A2 B2) (csub B3 A3)) (cmul (csub A4 B4) (csub B1 A1))),
      hmul_assoc (cmul (cmul (csub A2 B2) (csub B3 A3)) (cmul (csub A4 B4) (csub B1 A1))),
      hcore, hD]

-- ============================================================================
-- SECTION 5: Pappus Arbelos Chain, Archimedes Twin Circles, Soddy Hexlet,
-- Steiner Porism, and Ford-Farey Circles (Theorems 17-21)
-- ============================================================================

/-- **Theorem 17** (`pappus_arbelos_chain_all_n_tangency_and_height_law`):
    Exact all-`n : Int` Pappus Arbelos Chain theorem for diameters `a, b`:
    with `D_n = a^2 + a*b + b^2*n^2`, `2*D_n*r_n = a*b*(a+b)`, `2*D_n*x_n = a*(a+b)*(2*a+b)`,
    and exact height law `y_n = 2*n*r_n`, every circle `C_n` (`n : Int`) simultaneously satisfies:
    (i) internal tangency to the outer semicircle `((a+b)/2, 0; (a+b)/2)`;
    (ii) external tangency to the inner left semicircle `(a/2, 0; a/2)`;
    (iii) exact external tangency to its successor `C_{n+1}`. -/
theorem pappus_arbelos_chain_all_n_tangency_and_height_law (a b n : Int) :
    let Dn := a ^ 2 + a * b + b ^ 2 * n ^ 2;
    let Dn1 := a ^ 2 + a * b + b ^ 2 * (n + 1) ^ 2;
    let Rn := a * b * (a + b);
    let Xn := a * (a + b) * (2 * a + b);
    let Yn := 2 * n * Rn;
    let Yn1 := 2 * (n + 1) * Rn;
    (Xn - Dn * (a + b)) ^ 2 + Yn ^ 2 = (Dn * (a + b) - Rn) ^ 2 ∧
    (Xn - Dn * a) ^ 2 + Yn ^ 2 = (Dn * a + Rn) ^ 2 ∧
    (Dn * Xn - Dn1 * Xn) ^ 2 + (Dn * Yn1 - Dn1 * Yn) ^ 2 = (Dn * Rn + Dn1 * Rn) ^ 2 := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 18** (`archimedes_twin_circles_equal_radius_and_altitude`):
    Exact cleared polynomial proof of Archimedes' Twin Circles Theorem in an arbelos of
    diameters `a, b`: both left and right twin circles share the identical radius
    `r_A = a*b / (2*(a+b))` (tangent to the dividing line `x = a`, the outer semicircle, and
    their respective inner semicircles), with exact squared altitudes `y_L^2 = a^2*b/(a+b)`,
    `y_R^2 = a*b^2/(a+b)`, and `y_L^2 + y_R^2 = a*b`. -/
theorem archimedes_twin_circles_equal_radius_and_altitude (a b : Int) :
    let S := a + b;
    let rA := a * b;
    let xL := 2 * a * S - rA;
    let yL2 := 4 * a ^ 2 * b * S;
    let xR := 2 * a * S + rA;
    let yR2 := 4 * a * b ^ 2 * S;
    (xL - a * S) ^ 2 + yL2 = (a * S + rA) ^ 2 ∧
    (xL - S ^ 2) ^ 2 + yL2 = (S ^ 2 - rA) ^ 2 ∧
    (xR - (2 * a + b) * S) ^ 2 + yR2 = (b * S + rA) ^ 2 ∧
    (xR - S ^ 2) ^ 2 + yR2 = (S ^ 2 - rA) ^ 2 ∧
    yL2 + yR2 = 4 * a * b * S ^ 2 := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- **Theorem 19** (`soddy_hexlet_period_six_and_opposite_sum_conservation`):
    Exact proof of Soddy's (1936) 6-sphere Hexlet theorem:
    iterating the 3D Soddy-Gosset involution `h_{k+2} = A + B + C + h_{k+1} - h_k`
    around core spheres `(A, B, C)`:
    (i) preserves `Q₃(A, B, C, h_k, h_{k+1}) = Q₃(A, B, C, h₁, h₂)` at every step;
    (ii) closes identically with exact period 6 (`h₇ = h₁ ∧ h₈ = h₂`);
    (iii) conserves all three opposite-pair curvature sums
          `h₁ + h₄ = h₂ + h₅ = h₃ + h₆ = 2*(A + B + C)`. -/
theorem soddy_hexlet_period_six_and_opposite_sum_conservation (A B C h1 h2 : Int) :
    let S := A + B + C;
    let h3 := S + h2 - h1;
    let h4 := S + h3 - h2;
    let h5 := S + h4 - h3;
    let h6 := S + h5 - h4;
    let h7 := S + h6 - h5;
    let h8 := S + h7 - h6;
    soddyQ3 A B C h2 h3 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h3 h4 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h4 h5 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h5 h6 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h6 h1 = soddyQ3 A B C h1 h2 ∧
    h7 = h1 ∧ h8 = h2 ∧
    h1 + h4 = 2 * S ∧ h2 + h5 = 2 * S ∧ h3 + h6 = 2 * S := by
  dsimp only [soddyQ3]
  refine ⟨by grind, by grind, by grind, by grind, by grind,
          by grind, by grind, by grind, by grind, by grind⟩

/-- **Theorem 20** (`steiner_porism_rational_inversive_closures_n3_n4_n6`):
    Exact cleared polynomial Steiner Porism inversive-distance closures for `n = 3, 4, 6`:
    (i) `n = 3` (`δ = 7`): `R^2 + r^2 - d^2 = 14*R*r ↔ (R - r)^2 = d^2 + 12*R*r`;
    (ii) `n = 4` (`δ = 3`): `R^2 + r^2 - d^2 = 6*R*r ↔ (R - r)^2 = d^2 + 4*R*r`;
    (iii) `n = 6` (`δ = 5/3`): `3*(R^2 + r^2 - d^2) = 10*R*r ↔ 3*(R - r)^2 = 3*d^2 + 4*R*r`,
          certifying `d = 0 ∧ 0 < r ∧ r < R → R = 3*r` for the concentric 6-circle Steiner ring. -/
theorem steiner_porism_rational_inversive_closures_n3_n4_n6 (R r d : Int) :
    (R ^ 2 + r ^ 2 - d ^ 2 = 14 * R * r ↔ (R - r) ^ 2 = d ^ 2 + 12 * R * r) ∧
    (R ^ 2 + r ^ 2 - d ^ 2 = 6 * R * r ↔ (R - r) ^ 2 = d ^ 2 + 4 * R * r) ∧
    (3 * (R ^ 2 + r ^ 2 - d ^ 2) = 10 * R * r ↔ 3 * (R - r) ^ 2 = 3 * d ^ 2 + 4 * R * r) ∧
    (3 * (R ^ 2 + r ^ 2 - d ^ 2) = 10 * R * r → d = 0 → 0 < r → r < R → R = 3 * r) := by
  refine ⟨⟨by intro h; grind, by intro h; grind⟩,
          ⟨by intro h; grind, by intro h; grind⟩,
          ⟨by intro h; grind, by intro h; grind⟩, ?_⟩
  intro h6 hd0 hrpos hlt
  rw [hd0] at h6
  have hfac : (R - 3 * r) * (3 * R - r) = 0 := by grind
  rcases Int.mul_eq_zero.mp hfac with h1 | h2
  · omega
  · omega

/-- **Theorem 21** (`ford_circle_farey_tangency_and_mediant_descartes`):
    Exact Ford Circle Farey-neighbor tangency and mediant Descartes identity:
    for Ford circles `F(p₁/q₁)` and `F(p₂/q₂)` (centers `(p_k/q_k, 1/(2*q_k^2))`, radii `1/(2*q_k^2)`):
    (i) the cleared tangency deficit `(2*q₁*q₂*(p₁*q₂ - p₂*q₁))^2 + (q₂^2 - q₁^2)^2 - (q₂^2 + q₁^2)^2`
        equals `4*q₁^2*q₂^2*((p₁*q₂ - p₂*q₁)^2 - 1)`, vanishing for `q₁, q₂ ≠ 0` iff `(p₁*q₂ - p₂*q₁)^2 = 1`;
    (ii) the Farey mediant curvature `2*(q₁ + q₂)^2` satisfies Descartes' equation with the
         real axis (`b₀ = 0`) identically: `Q₂(0, 2*q₁^2, 2*q₂^2, 2*(q₁ + q₂)^2) = 0`. -/
theorem ford_circle_farey_tangency_and_mediant_descartes (p1 q1 p2 q2 : Int) :
    (2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 - (q2 ^ 2 + q1 ^ 2) ^ 2
      = 4 * q1 ^ 2 * q2 ^ 2 * ((p1 * q2 - p2 * q1) ^ 2 - 1) ∧
    (q1 ≠ 0 → q2 ≠ 0 →
      ((2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 = (q2 ^ 2 + q1 ^ 2) ^ 2
        ↔ (p1 * q2 - p2 * q1) ^ 2 = 1)) ∧
    descartesQ2 0 (2 * q1 ^ 2) (2 * q2 ^ 2) (2 * (q1 + q2) ^ 2) = 0 := by
  have hid : (2 * q1 * q2 * (p1 * q2 - p2 * q1)) ^ 2 + (q2 ^ 2 - q1 ^ 2) ^ 2 - (q2 ^ 2 + q1 ^ 2) ^ 2
      = 4 * q1 ^ 2 * q2 ^ 2 * ((p1 * q2 - p2 * q1) ^ 2 - 1) := by grind
  refine ⟨hid, ?_, by dsimp only [descartesQ2]; grind⟩
  intro hq1 hq2
  constructor
  · intro heq
    have hz : (4 * q1 ^ 2 * q2 ^ 2) * ((p1 * q2 - p2 * q1) ^ 2 - 1) = 0 := by omega
    have hq1_sq : q1 ^ 2 ≠ 0 := fun h => hq1 (sq_eq_zero_int h)
    have hq2_sq : q2 ^ 2 ≠ 0 := fun h => hq2 (sq_eq_zero_int h)
    have hpref : 4 * q1 ^ 2 * q2 ^ 2 ≠ 0 := by
      have h1 : 4 * q1 ^ 2 ≠ 0 := Int.mul_ne_zero (by omega) hq1_sq
      exact Int.mul_ne_zero h1 hq2_sq
    rcases Int.mul_eq_zero.mp hz with h0 | h1
    · exact absurd h0 hpref
    · omega
  · intro h1
    have : (p1 * q2 - p2 * q1) ^ 2 - 1 = 0 := by omega
    rw [this] at hid; grind

-- ============================================================================
-- SECTION 6: Poncelet-Fuss Bicentric Closure (n=3, 4, 6), Monge Radical Axis,
-- All-d Power-of-a-Point & Stewart-Apollonius, and Planar Cayley-Menger (Theorems 22-26)
-- ============================================================================

/-- **Theorem 22** (`euler_chapple_and_fuss_n4_bicentric_sos`):
    Exact bicentric closure inequalities for triangles (`n = 3`, Euler-Chapple) and
    bicentric quadrilaterals (`n = 4`, Fuss 1798):
    (i) `R^2 - 2*R*r = d^2` with `0 < R` implies `2*r ≤ R` (equality iff `d = 0`);
    (ii) `(R^2 - d^2)^2 = 2*r^2*(R^2 + d^2)` yields the exact SOS deficit
         `(R^2 - 2*r^2)*(R^2 + d^2) = d^2*(3*R^2 - d^2)`, implying `2*r^2 ≤ R^2`
         (equality iff `d = 0`) whenever `0 < R` and `0 ≤ d ≤ R`. -/
theorem euler_chapple_and_fuss_n4_bicentric_sos (R r d : Int) (hR : 0 < R) :
    (R ^ 2 - 2 * R * r = d ^ 2 → 2 * r ≤ R ∧ (2 * r = R ↔ d = 0)) ∧
    ((R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2) - d ^ 2 * (3 * R ^ 2 - d ^ 2)
      = (R ^ 2 - d ^ 2) ^ 2 - 2 * r ^ 2 * (R ^ 2 + d ^ 2)) ∧
    ((R ^ 2 - d ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + d ^ 2) → 0 ≤ d → d ≤ R →
      2 * r ^ 2 ≤ R ^ 2 ∧ (2 * r ^ 2 = R ^ 2 ↔ d = 0)) := by
  have hR2 : 0 < R ^ 2 := by
    have hsq : R ^ 2 = R * R := by grind
    rw [hsq]; exact Int.mul_pos hR hR
  refine ⟨?_, by grind, ?_⟩
  · intro heul
    have hd2 := sq_nonneg_int d
    have hmul : R * (R - 2 * r) = d ^ 2 := by grind
    have hle : 2 * r ≤ R := by
      by_cases h : 2 * r ≤ R
      · exact h
      · have : R - 2 * r < 0 := by omega
        have : R * (R - 2 * r) < 0 := by
          have hp := Int.mul_pos hR (by omega : 0 < -(R - 2 * r))
          have hf : R * (-(R - 2 * r)) = -(R * (R - 2 * r)) := by grind
          omega
        omega
    refine ⟨hle, ?_⟩
    constructor
    · intro heq; rw [heq] at hmul; exact sq_eq_zero_int (by grind)
    · intro hd0; rw [hd0] at hmul
      rcases Int.mul_eq_zero.mp (by grind : R * (R - 2 * r) = 0) with h0 | h1
      · omega
      · omega
  · intro hfuss hd0 hdR
    have hdef : (R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2) = d ^ 2 * (3 * R ^ 2 - d ^ 2) := by grind
    have hd2_nn := sq_nonneg_int d
    have hden_pos : 0 < R ^ 2 + d ^ 2 := by omega
    have hd2_le_R2 : d ^ 2 ≤ R ^ 2 := by
      have hf : R ^ 2 - d ^ 2 = (R - d) * (R + d) := by grind
      have hp := Int.mul_nonneg (by omega : 0 ≤ R - d) (by omega : 0 ≤ R + d)
      omega
    have h3pos : 0 < 3 * R ^ 2 - d ^ 2 := by omega
    have hrhs_nn : 0 ≤ d ^ 2 * (3 * R ^ 2 - d ^ 2) := Int.mul_nonneg hd2_nn (by omega)
    have hle : 2 * r ^ 2 ≤ R ^ 2 := by
      by_cases h : 2 * r ^ 2 ≤ R ^ 2
      · exact h
      · have hp := Int.mul_pos (by omega : 0 < -(R ^ 2 - 2 * r ^ 2)) hden_pos
        have hf : -(R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2) = -((R ^ 2 - 2 * r ^ 2) * (R ^ 2 + d ^ 2)) := by grind
        omega
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hz : d ^ 2 * (3 * R ^ 2 - d ^ 2) = 0 := by rw [← hdef, heq]; grind
      rcases Int.mul_eq_zero.mp hz with h0 | h1
      · exact sq_eq_zero_int h0
      · omega
    · intro hd0'
      rw [hd0'] at hdef
      rcases Int.mul_eq_zero.mp (by grind : (R ^ 2 - 2 * r ^ 2) * (R ^ 2 + 0 ^ 2) = 0) with h0 | h1
      · omega
      · omega

/-- **Theorem 23** (`fuss_n6_bicentric_hexagon_exact_bound`):
    Exact Fuss (1798) bicentric hexagon (`n = 6`) closure identity, `(u, v)` normal form,
    and positive-coefficient polynomial proof of the sharp bound `4*r^2 ≤ 3*R^2` (equality iff `d = 0`):
    writing `F₆ = 3*(R^2-d^2)^4 - 4*r^2*(R^2+d^2)*(R^2-d^2)^2 - 16*r^4*d^2*R^2` and `t = R^2 - d^2`,
    (i) `4*F₆ + 12*d^2*(6*t^3 + 11*t^2*d^2 + 9*t*d^4 + 3*d^6)
         = (3*R^2 - 4*r^2) * (4*(R^2 + d^2)*t^2 + 4*d^2*R^2*(3*R^2 + 4*r^2))`;
    (ii) under `R = u + v`, `d = u - v`, `r = 2*u*v`, `F₆ = 256*u^4*v^4*(3 - 2*(u^2+v^2) - (u^2-v^2)^2)`;
    (iii) if `F₆ = 0`, `0 ≤ d < R`, then `4*r^2 ≤ 3*R^2` with equality iff `d = 0`. -/
theorem fuss_n6_bicentric_hexagon_exact_bound (R r d u v : Int) :
    let F6 := fun RR rr dd : Int =>
      3 * (RR ^ 2 - dd ^ 2) ^ 4 - 4 * rr ^ 2 * (RR ^ 2 + dd ^ 2) * (RR ^ 2 - dd ^ 2) ^ 2
        - 16 * rr ^ 4 * dd ^ 2 * RR ^ 2;
    let t := R ^ 2 - d ^ 2;
    4 * F6 R r d + 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6)
      = (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) ∧
    F6 (u + v) (2 * u * v) (u - v) = 256 * u ^ 4 * v ^ 4 * (3 - 2 * (u ^ 2 + v ^ 2) - (u ^ 2 - v ^ 2) ^ 2) ∧
    (F6 R r d = 0 → 0 ≤ d → d < R → 4 * r ^ 2 ≤ 3 * R ^ 2 ∧ (4 * r ^ 2 = 3 * R ^ 2 ↔ d = 0)) := by
  dsimp only
  have hid1 : 4 * (3 * (R ^ 2 - d ^ 2) ^ 4 - 4 * r ^ 2 * (R ^ 2 + d ^ 2) * (R ^ 2 - d ^ 2) ^ 2
          - 16 * r ^ 4 * d ^ 2 * R ^ 2)
        + 12 * d ^ 2 * (6 * (R ^ 2 - d ^ 2) ^ 3 + 11 * (R ^ 2 - d ^ 2) ^ 2 * d ^ 2
          + 9 * (R ^ 2 - d ^ 2) * d ^ 4 + 3 * d ^ 6)
      = (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * (R ^ 2 - d ^ 2) ^ 2
          + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) := by grind
  have hid2 : 3 * ((u + v) ^ 2 - (u - v) ^ 2) ^ 4
        - 4 * (2 * u * v) ^ 2 * ((u + v) ^ 2 + (u - v) ^ 2) * ((u + v) ^ 2 - (u - v) ^ 2) ^ 2
        - 16 * (2 * u * v) ^ 4 * (u - v) ^ 2 * (u + v) ^ 2
      = 256 * u ^ 4 * v ^ 4 * (3 - 2 * (u ^ 2 + v ^ 2) - (u ^ 2 - v ^ 2) ^ 2) := by grind
  refine ⟨hid1, hid2, ?_⟩
  intro hf6 hd0 hdlt
  rw [hf6] at hid1
  let t := R ^ 2 - d ^ 2
  have hR_pos : 0 < R := by omega
  have hR2 : 0 < R ^ 2 := by
    have hsq : R ^ 2 = R * R := by grind
    rw [hsq]; exact Int.mul_pos hR_pos hR_pos
  have hd2_nn := sq_nonneg_int d
  have hr2_nn := sq_nonneg_int r
  have ht_pos : 0 < t := by
    have hf : t = (R - d) * (R + d) := by grind
    rw [hf]; exact Int.mul_pos (by omega) (by omega)
  have ht2_pos : 0 < t ^ 2 := by
    have hsq : t ^ 2 = t * t := by grind
    rw [hsq]; exact Int.mul_pos ht_pos ht_pos
  have ht3_pos : 0 < t ^ 3 := by
    have hc : t ^ 3 = t ^ 2 * t := by grind
    rw [hc]; exact Int.mul_pos ht2_pos ht_pos
  have hd4_nn : 0 ≤ d ^ 4 := by
    have hq : d ^ 4 = (d ^ 2) ^ 2 := by grind
    rw [hq]; exact sq_nonneg_int _
  have hd6_nn : 0 ≤ d ^ 6 := by
    have h6 : d ^ 6 = (d ^ 3) ^ 2 := by grind
    rw [h6]; exact sq_nonneg_int _
  have htail_inner_pos : 0 < 6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6 := by
    have p1 : 0 ≤ t ^ 2 * d ^ 2 := Int.mul_nonneg (by omega) hd2_nn
    have p2 : 0 ≤ t * d ^ 4 := Int.mul_nonneg (by omega) hd4_nn
    have a1 : 11 * t ^ 2 * d ^ 2 = 11 * (t ^ 2 * d ^ 2) := by grind
    have a2 : 9 * t * d ^ 4 = 9 * (t * d ^ 4) := by grind
    omega
  have htail_nn : 0 ≤ 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6) :=
    Int.mul_nonneg (by omega) (by omega)
  have hcoeff_pos : 0 < 4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2) := by
    have c1 : 0 < 4 * (R ^ 2 + d ^ 2) * t ^ 2 := Int.mul_pos (by omega) ht2_pos
    have c2 : 0 ≤ 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  have hid1t : 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6)
      = (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) := by
    dsimp only [t]; omega
  have hle : 4 * r ^ 2 ≤ 3 * R ^ 2 := by
    by_cases h : 4 * r ^ 2 ≤ 3 * R ^ 2
    · exact h
    · have hp := Int.mul_pos (by omega : 0 < -(3 * R ^ 2 - 4 * r ^ 2)) hcoeff_pos
      have hf : -(3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2))
          = -((3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2))) := by grind
      omega
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hz : 12 * d ^ 2 * (6 * t ^ 3 + 11 * t ^ 2 * d ^ 2 + 9 * t * d ^ 4 + 3 * d ^ 6) = 0 := by
      have h0 : 3 * R ^ 2 - 4 * r ^ 2 = 0 := by omega
      rw [h0] at hid1t; grind
    rcases Int.mul_eq_zero.mp hz with h0 | h1
    · exact sq_eq_zero_int (by omega)
    · omega
  · intro hd0'
    have hcoeff0 : 0 < 4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2) := hcoeff_pos
    have hzero : (3 * R ^ 2 - 4 * r ^ 2) * (4 * (R ^ 2 + d ^ 2) * t ^ 2 + 4 * d ^ 2 * R ^ 2 * (3 * R ^ 2 + 4 * r ^ 2)) = 0 := by
      rw [← hid1t, hd0']; grind
    rcases Int.mul_eq_zero.mp hzero with h0 | h1
    · omega
    · omega

/-- **Theorem 24** (`radical_axis_concurrence_and_coaxal_power_pencil`):
    Exact Monge radical-axis linearity, concurrence, and coaxal pencil conservation:
    for three circles `C_k = (c_{kx}, c_{ky}; r_k)` with powers `P_k(x, y) = (x-c_{kx})^2 + (y-c_{ky})^2 - r_k^2`,
    (i) the quadratic terms `x^2 + y^2` cancel identically, yielding the linear radical-axis form;
    (ii) `(P₁ - P₂) + (P₂ - P₃) = P₁ - P₃` (if `P` lies on two radical axes, it lies on the third);
    (iii) any weighted pencil combination satisfies `w₁*P₁ + w₂*P₂ = (w₁ + w₂)*P₁ + w₂*(P₂ - P₁)`,
          so every point on the radical axis `P₁ = P₂` has identical power across the coaxal pencil
          when `w₁ + w₂ = 1`. -/
theorem radical_axis_concurrence_and_coaxal_power_pencil
    (px py c1x c1y r1 c2x c2y r2 c3x c3y r3 w1 w2 : Int) :
    let P1 := (px - c1x) ^ 2 + (py - c1y) ^ 2 - r1 ^ 2;
    let P2 := (px - c2x) ^ 2 + (py - c2y) ^ 2 - r2 ^ 2;
    let P3 := (px - c3x) ^ 2 + (py - c3y) ^ 2 - r3 ^ 2;
    (P1 - P2 = 2 * (c2x - c1x) * px + 2 * (c2y - c1y) * py
               + ((c1x ^ 2 + c1y ^ 2 - r1 ^ 2) - (c2x ^ 2 + c2y ^ 2 - r2 ^ 2))) ∧
    (P1 - P2) + (P2 - P3) = P1 - P3 ∧
    (P1 = P2 → P2 = P3 → P1 = P3) ∧
    w1 * P1 + w2 * P2 = (w1 + w2) * P1 + w2 * (P2 - P1) ∧
    (P1 = P2 → w1 + w2 = 1 → w1 * P1 + w2 * P2 = P1) := by
  dsimp only
  refine ⟨by grind, by omega, by intro h1 h2; omega, by grind, by intro h1 h2; rw [h1]; grind⟩

/-- **Theorem 25** (`all_d_power_of_point_and_orthogonal_circle_criterion`):
    Universal all-dimension `d : Nat` Stewart-Apollonius midpoint-power identity and orthogonal
    sphere power criterion:
    for any `P, A, B : Nat → Int` in `Z^d` and radii `r, r₂ : Int`,
    (i) `2*(‖P - A‖^2 + ‖P - B‖^2) = ‖2*P - (A + B)‖^2 + ‖A - B‖^2`;
    (ii) for any radius `r`, the average power of `A` and `B` relative to `(P; r)` equals
         the midpoint power plus one-quarter squared chord length (cleared by 4):
         `2*((‖P - A‖^2 - r^2) + (‖P - B‖^2 - r^2)) = (‖2*P - (A + B)‖^2 - 4*r^2) + ‖A - B‖^2`;
    (iii) two spheres `(P; r)` and `(A; r₂)` are orthogonal (`‖P - A‖^2 = r^2 + r₂^2`) iff
          the power of center `A` with respect to `(P; r)` equals `r₂^2` (equivalently, the
          power of center `P` with respect to `(A; r₂)` equals `r^2`). -/
theorem all_d_power_of_point_and_orthogonal_circle_criterion
    (P A B : Nat → Int) (r r2 : Int) (d : Nat) :
    let dPA := sum1 (fun i => (P i - A i) ^ 2) d;
    let dPB := sum1 (fun i => (P i - B i) ^ 2) d;
    let dAB := sum1 (fun i => (A i - B i) ^ 2) d;
    let d2PM := sum1 (fun i => (2 * P i - A i - B i) ^ 2) d;
    2 * (dPA + dPB) = d2PM + dAB ∧
    2 * ((dPA - r ^ 2) + (dPB - r ^ 2)) = (d2PM - 4 * r ^ 2) + dAB ∧
    (dPA = r ^ 2 + r2 ^ 2 ↔ dPA - r ^ 2 = r2 ^ 2) ∧
    (dPA = r ^ 2 + r2 ^ 2 ↔ dPA - r2 ^ 2 = r ^ 2) := by
  dsimp only
  have hid : ∀ m : Nat,
      2 * (sum1 (fun i => (P i - A i) ^ 2) m + sum1 (fun i => (P i - B i) ^ 2) m)
        = sum1 (fun i => (2 * P i - A i - B i) ^ 2) m + sum1 (fun i => (A i - B i) ^ 2) m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ k ihk => rw [sum1, sum1, sum1, sum1]; grind
  exact ⟨hid d, by have h := hid d; omega, by omega, by omega⟩

/-- **Theorem 26** (`ptolemaic_cayley_menger_six_edge_identity`):
    Exact 4-point planar Cayley-Menger determinant vanishing theorem:
    for ANY four points `(x₁,y₁), (x₂,y₂), (x₃,y₃), (x₄,y₄) ∈ Z^2` with pairwise squared distances
    `d_{ij} = (x_i - x_j)^2 + (y_i - y_j)^2`, the 5×5 Cayley-Menger determinant `detCM4` vanishes
    identically (`detCM4 = 0`), certifying the exact 6-edge syzygy of planar quadrilaterals. -/
theorem ptolemaic_cayley_menger_six_edge_identity (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let d12 := (x1 - x2) ^ 2 + (y1 - y2) ^ 2;
    let d13 := (x1 - x3) ^ 2 + (y1 - y3) ^ 2;
    let d14 := (x1 - x4) ^ 2 + (y1 - y4) ^ 2;
    let d23 := (x2 - x3) ^ 2 + (y2 - y3) ^ 2;
    let d24 := (x2 - x4) ^ 2 + (y2 - y4) ^ 2;
    let d34 := (x3 - x4) ^ 2 + (y3 - y4) ^ 2;
    detCM4 d12 d13 d14 d23 d24 d34 = 0 := by
  dsimp only [detCM4, det4, det3]
  grind

end ApollonianDescartesCaseyGeometry
