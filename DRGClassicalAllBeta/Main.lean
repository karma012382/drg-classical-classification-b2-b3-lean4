/-
No finite distance-regular graph has classical parameters (d,2,1,β) with d ≥ 3 and β ≤ 2^d - 2.
Self-contained over Mathlib: everything is derived from the definition of a distance-regular graph; no theorem on Krein
parameters, local spectra, Terwilliger algebras or thinness is quoted.

Plan.  A: distance matrices.  B: three layer sums U, J, G of a local eigenvector and their first recurrence.
C: closed forms of U, J, G at every distance.  E: resolution of the identity on the neighbours of a vertex.
F: integrality of the local eigenvalues.  G: sum of squares of integers on one layer.  P: polynomial inequalities.
H, I, J: the averaged form and its sign.  K, L: traces, feasible eigenvalues, multiplicities.
D, M: definitions and the main theorem.  N: the graph Bil₂(3 × 3) meets the definition at β = 2^3 - 1.
Sections A and D contain the definitions and general lemmas.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

section partA
section P1
open Finset

namespace DRGClassicalAllBeta

/-- Distance-regular graph of diameter `d` with intersection numbers `b i`, `c i`. -/
structure IsDRG {V : Type*} (G : SimpleGraph V) (d : ℕ) (b c : ℕ → ℕ) : Prop where
  conn : G.Connected
  diam_le : ∀ x y, G.dist x y ≤ d
  diam_eq : ∃ x y, G.dist x y = d
  hb : ∀ x y, {z | G.Adj y z ∧ G.dist x z = G.dist x y + 1}.ncard = b (G.dist x y)
  hc : ∀ x y, {z | G.Adj y z ∧ G.dist x z + 1 = G.dist x y}.ncard = c (G.dist x y)

/-- What the proof uses: a distance function with the three-term rule. -/
structure Sys {V : Type*} [Fintype V] (D : V → V → ℕ) (d : ℕ) (b c : ℕ → ℝ) : Prop where
  symm : ∀ x y, D x y = D y x
  zero : ∀ x y, D x y = 0 ↔ x = y
  le : ∀ x y, D x y ≤ d
  tri : ∀ x y z, D x z ≤ D x y + D y z
  step : ∀ (f : ℕ → ℝ) (x y : V), ∑ z, (if D y z = 1 then (1:ℝ) else 0) * f (D x z)
    = c (D x y) * f (D x y - 1) + (b 0 - b (D x y) - c (D x y)) * f (D x y) + b (D x y) * f (D x y + 1)

theorem IsDRG.sys {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} {b c : ℕ → ℕ}
    (h : IsDRG G d b c) : Sys (fun x y => G.dist x y) d (fun i => (b i : ℝ)) (fun i => (c i : ℝ)) := by
  classical
  have cardR : ∀ (p : V → Prop) [DecidablePred p], (({z | p z}.ncard : ℕ) : ℝ) = ∑ z, if p z then (1:ℝ) else 0 := by
    intro p _
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
    congr 2; ext z; simp
  have B : ∀ x y, (b (G.dist x y) : ℝ) = ∑ z, if G.dist y z = 1 ∧ G.dist x z = G.dist x y + 1 then (1:ℝ) else 0 := by
    intro x y
    rw [← h.hb x y, cardR]; exact sum_congr rfl fun z _ => by by_cases hz : G.Adj y z <;> simp [hz, SimpleGraph.dist_eq_one_iff_adj]
  have C : ∀ x y, (c (G.dist x y) : ℝ) = ∑ z, if G.dist y z = 1 ∧ G.dist x z + 1 = G.dist x y then (1:ℝ) else 0 := by
    intro x y
    rw [← h.hc x y, cardR]; exact sum_congr rfl fun z _ => by by_cases hz : G.Adj y z <;> simp [hz, SimpleGraph.dist_eq_one_iff_adj]
  have K : ∀ y, (b 0 : ℝ) = ∑ z, if G.dist y z = 1 then (1:ℝ) else 0 := by
    intro y
    have := B y y
    simpa using this
  refine ⟨fun x y => SimpleGraph.dist_comm, fun x y => h.conn.dist_eq_zero_iff, h.diam_le,
    fun x y z => h.conn.dist_triangle, ?_⟩
  intro f x y
  have key : ∀ z, (if G.dist y z = 1 then (1:ℝ) else 0) * f (G.dist x z)
      = (if G.dist y z = 1 ∧ G.dist x z + 1 = G.dist x y then (1:ℝ) else 0) * (f (G.dist x y - 1) - f (G.dist x y))
      + (if G.dist y z = 1 then (1:ℝ) else 0) * f (G.dist x y)
      + (if G.dist y z = 1 ∧ G.dist x z = G.dist x y + 1 then (1:ℝ) else 0) * (f (G.dist x y + 1) - f (G.dist x y)) := by
    intro z
    by_cases hz : G.dist y z = 1
    · have t1 : G.dist x z ≤ G.dist x y + G.dist y z := h.conn.dist_triangle
      have t2 : G.dist x y ≤ G.dist x z + G.dist z y := h.conn.dist_triangle
      rw [SimpleGraph.dist_comm (u := z)] at t2
      rcases (by omega : G.dist x z + 1 = G.dist x y ∨ G.dist x z = G.dist x y ∨ G.dist x z = G.dist x y + 1) with e | e | e
      · have e' : G.dist x y - 1 = G.dist x z := by omega
        have : ¬ G.dist x z = G.dist x y + 1 := by omega
        simp [hz, e, this, e']
      · have : ¬ G.dist x z + 1 = G.dist x y := by omega
        simp [hz, e]
      · have : ¬ G.dist x z + 1 = G.dist x y := by omega
        simp [hz, e]
        intro; omega
    · simp [hz]
  simp only [key, sum_add_distrib, ← sum_mul]
  rw [← C, ← B, ← K]; ring

end DRGClassicalAllBeta
end P1

section P2
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

/-- The matrix with entry `f (D x y)`. -/
def M (D : V → V → ℕ) (f : ℕ → ℝ) : Matrix V V ℝ := Matrix.of fun x y => f (D x y)
/-- Indicator of the value `i`. -/
def dl (i : ℕ) : ℕ → ℝ := fun j => if j = i then 1 else 0
/-- The three-term rule. -/
def up (b c f : ℕ → ℝ) : ℕ → ℝ := fun i => c i * f (i - 1) + (b 0 - b i - c i) * f i + b i * f (i + 1)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem M_apply (f : ℕ → ℝ) (x y : V) : M D f x y = f (D x y) := rfl

omit [DecidableEq V] in
theorem M_tr (h : Sys D d b c) (f : ℕ → ℝ) : (M D f)ᵀ = M D f := by
  ext x y; simp [h.symm y x]

omit [DecidableEq V] in
theorem M_congr (h : Sys D d b c) {f g : ℕ → ℝ} (e : ∀ i ≤ d, f i = g i) : M D f = M D g := by
  ext x y; exact e _ (h.le x y)

omit [DecidableEq V] in
theorem A_mul (h : Sys D d b c) (f : ℕ → ℝ) : M D (dl 1) * M D f = M D (up b c f) := by
  ext x y
  simp only [mul_apply, M_apply, dl, up]
  rw [h.symm x y, ← h.step f y x]
  exact sum_congr rfl fun z _ => by rw [h.symm z y]

omit [DecidableEq V] in
theorem A_eig (h : Sys D d b c) {u : ℕ → ℝ} {θ : ℝ} (hu : ∀ i ≤ d, up b c u i = θ * u i) :
    M D (dl 1) * M D u = θ • M D u := by
  rw [A_mul h, M_congr h hu]; rfl

theorem M_dl0 (h : Sys D d b c) : M D (dl 0) = 1 := by
  ext x y; simp [dl, one_apply, h.zero]

/-- A matrix of cosines is a multiple of its own square. -/
theorem sq_scalar (h : Sys D d b c) (hc : ∀ i, 1 ≤ i → i ≤ d → c i ≠ 0) {u : ℕ → ℝ} {θ : ℝ}
    (hu : ∀ i ≤ d, up b c u i = θ * u i) : ∃ κ : ℝ, M D u * M D u = κ • M D u := by
  have P : ∀ i, (i ≤ d → ∃ s : ℝ, M D (dl i) * M D u = s • M D u) ∧
      (i + 1 ≤ d → ∃ s : ℝ, M D (dl (i + 1)) * M D u = s • M D u) := by
    intro i
    induction i with
    | zero => exact ⟨fun _ => ⟨1, by rw [M_dl0 h]; simp⟩, fun _ => ⟨θ, A_eig h hu⟩⟩
    | succ i ih =>
      refine ⟨ih.2, fun hi => ?_⟩
      obtain ⟨s, hs⟩ := ih.1 (by omega)
      obtain ⟨r, hr⟩ := ih.2 (by omega)
      have e : M D (dl 1) * M D (dl (i + 1)) = c (i + 2) • M D (dl (i + 2))
          + (b 0 - b (i + 1) - c (i + 1)) • M D (dl (i + 1)) + b i • M D (dl i) := by
        rw [A_mul h]; ext x y
        simp only [M_apply, up, dl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases h1 : D x y = i + 2
        · simp [h1]
        by_cases h2 : D x y = i + 1
        · simp [h2]
        by_cases h3 : D x y = i
        · have : ¬ i - 1 = i + 1 := by omega
          simp [h3, this]
        have : ¬ D x y - 1 = i + 1 := by omega
        simp [h1, h2, h3, this]
      have n : c (i + 2) ≠ 0 := hc _ (by omega) (by omega)
      have e2 : c (i + 2) • (M D (dl (i + 2)) * M D u)
          = (r * θ - (b 0 - b (i + 1) - c (i + 1)) * r - b i * s) • M D u := by
        have := congrArg (· * M D u) e
        simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, hr, hs, Matrix.mul_smul, A_eig h hu] at this
        have k : c (i + 2) • (M D (dl (i + 2)) * M D u) = r • θ • M D u
          - (b 0 - b (i + 1) - c (i + 1)) • r • M D u - b i • s • M D u := by rw [this]; abel
        rw [k]; module
      refine ⟨(c (i + 2))⁻¹ * (r * θ - (b 0 - b (i + 1) - c (i + 1)) * r - b i * s), ?_⟩
      rw [mul_smul, ← e2, smul_smul, inv_mul_cancel₀ n, one_smul]
  choose! s hs using fun i => (P i).1
  have e : M D u = ∑ i ∈ range (d + 1), u i • M D (dl i) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, M_apply, dl, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (range (d + 1)) (D x y) u, ite_eq_left (mem_range.2 (Nat.lt_succ_of_le (h.le x y)))]
  refine ⟨∑ i ∈ range (d + 1), u i * s i, ?_⟩
  conv_lhs => lhs; rw [e]
  rw [Finset.sum_mul, Finset.sum_smul]
  refine sum_congr rfl fun i hi => ?_
  rw [Matrix.smul_mul, hs i (Nat.lt_succ_iff.1 (mem_range.1 hi)), smul_smul]

/-- `A² = b₀ + a₁ A + c₂ A₂`. -/
theorem A_sq (h : Sys D d b c) : M D (dl 1) * M D (dl 1)
    = b 0 • 1 + (b 0 - b 1 - c 1) • M D (dl 1) + c 2 • M D (dl 2) := by
  rw [A_mul h, ← M_dl0 h]; ext x y
  simp only [M_apply, up, dl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases (by omega : D x y = 0 ∨ D x y = 1 ∨ D x y = 2 ∨ 3 ≤ D x y) with e | e | e | e
  · simp [e]
  · simp [e]
  · simp [e]
  · have h1 : ¬ D x y - 1 = 1 := by omega
    have h2 : ¬ D x y = 1 := by omega
    have h3 : ¬ D x y = 0 := by omega
    have h4 : ¬ D x y = 2 := by omega
    simp [h1, h2, h3, h4]

end DRGClassicalAllBeta
end P2

section P4
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

/-- The quadratic kernel `(A - θ₁)(A - θ₂)` as a function of the distance. -/
def qq (b c : ℕ → ℝ) (θ₁ θ₂ : ℝ) : ℕ → ℝ := fun i =>
  (b 0 + θ₁ * θ₂) * dl 0 i + (b 0 - b 1 - c 1 - θ₁ - θ₂) * dl 1 i + c 2 * dl 2 i

/-- One local identity for every diameter: the products of two columns of the first cosine matrix
are sent by `(A - θ₁)(A - θ₂)` to constant vectors. No Krein parameter is quoted. -/
theorem const_rows (h : Sys D d b c) (hc : ∀ i, 1 ≤ i → i ≤ d → c i ≠ 0) {u : ℕ → ℝ} {θ₁ θ₂ e₁ e₀ : ℝ}
    (hu : ∀ i ≤ d, up b c u i = θ₁ * u i)
    (hs : ∀ i ≤ d, up b c (fun j => u j ^ 2) i = θ₂ * u i ^ 2 + e₁ * u i + e₀) (x x' z z' : V) :
    ∑ y, qq b c θ₁ θ₂ (D x y) * (u (D z y) * u (D z' y))
      = ∑ y, qq b c θ₁ θ₂ (D x' y) * (u (D z y) * u (D z' y)) := by
  obtain ⟨κ, hκ⟩ := sq_scalar h hc hu
  set A := M D (dl 1) with hA
  set U := M D u with hU
  set S := M D (fun j => u j ^ 2) with hS
  set J := M D (fun _ => (1:ℝ)) with hJ
  have AJ : A * J = b 0 • J := by
    rw [hA, hJ, A_mul h]; ext x y; simp [up]
  have JA : J * A = b 0 • J := by
    have := congrArg transpose AJ
    rwa [transpose_mul, transpose_smul, hA, hJ, M_tr h, M_tr h] at this
  have AU : A * U = θ₁ • U := A_eig h hu
  have AS : A * S = θ₂ • S + e₁ • U + e₀ • J := by
    rw [hA, hS, A_mul h, M_congr h hs]; ext x y
    simp only [hU, hJ, M_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  set Q := M D (qq b c θ₁ θ₂) with hQ
  have Qe : Q = A * A - (θ₁ + θ₂) • A + (θ₁ * θ₂) • (1 : Matrix V V ℝ) := by
    rw [hA, A_sq h, ← M_dl0 h]; ext x y
    simp only [hQ, qq, M_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have QS : Q * S = (e₀ * (b 0 - θ₁)) • J := by
    rw [Qe]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, AS, Matrix.mul_add,
      Matrix.mul_smul, AU, AJ, Matrix.one_mul]
    module
  have JQ : J * Q = (b 0 * b 0 - (θ₁ + θ₂) * b 0 + θ₁ * θ₂) • J := by
    rw [Qe]
    simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, JA, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    module
  have QT : Qᵀ = Q := M_tr h _
  let G : Matrix V (V × V) ℝ := Matrix.of fun y p => u (D p.1 y) * u (D p.2 y)
  have GG : G * Gᵀ = κ ^ 2 • S := by
    ext y y'
    have e := congrFun (congrFun hκ y) y'
    simp only [mul_apply, Matrix.smul_apply, smul_eq_mul, hU, M_apply] at e
    simp only [mul_apply, transpose_apply, G, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hS, M_apply]
    rw [← mul_pow, ← e, sq, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    rw [h.symm y a, h.symm y a']; ring
  obtain ⟨C, HH⟩ : ∃ C : ℝ, (Q * G) * (Q * G)ᵀ = C • J := by
    refine ⟨κ ^ 2 * (e₀ * (b 0 - θ₁)) * (b 0 * b 0 - (θ₁ + θ₂) * b 0 + θ₁ * θ₂), ?_⟩
    rw [transpose_mul, QT, Matrix.mul_assoc, ← Matrix.mul_assoc G, GG]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, QS, JQ, smul_smul]
    congr 1; ring
  have H1 : ∀ x x', ∑ p, (Q * G) x p * (Q * G) x' p = C := by
    intro x x'
    have := congrFun (congrFun HH x) x'
    rw [mul_apply] at this
    simp only [transpose_apply] at this
    rw [this]; simp [hJ]
  have Z : ∑ p, ((Q * G) x p - (Q * G) x' p) ^ 2 = 0 := by
    have : ∀ p, ((Q * G) x p - (Q * G) x' p) ^ 2 = (Q * G) x p * (Q * G) x p
        - 2 * ((Q * G) x p * (Q * G) x' p) + (Q * G) x' p * (Q * G) x' p := fun p => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, H1]; ring
  have := (sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).1 Z (z, z') (mem_univ _)
  have e := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
  simpa only [mul_apply, hQ, M_apply, G, Matrix.of_apply] using e

/-- The value of the constant, read at `x = z`. -/
def KK (b c : ℕ → ℝ) (u : ℕ → ℝ) (θ₁ θ₂ : ℝ) : ℝ := (b 0 + θ₁ * θ₂) * u 0
  + (b 0 - b 1 - c 1 - θ₁ - θ₂) * u 1 * θ₁ + u 2 * (θ₁ * θ₁ - b 0 - (b 0 - b 1 - c 1) * θ₁)

theorem const_value (h : Sys D d b c) {u : ℕ → ℝ} {θ₁ θ₂ : ℝ}
    (hu : ∀ i ≤ d, up b c u i = θ₁ * u i) (z z' : V) :
    ∑ y, qq b c θ₁ θ₂ (D z y) * (u (D z y) * u (D z' y)) = KK b c u θ₁ θ₂ * u (D z z') := by
  have AU := A_eig h hu
  have e : M D (fun i => qq b c θ₁ θ₂ i * u i) = ((b 0 + θ₁ * θ₂) * u 0) • (1 : Matrix V V ℝ)
      + ((b 0 - b 1 - c 1 - θ₁ - θ₂) * u 1) • M D (dl 1)
      + u 2 • (M D (dl 1) * M D (dl 1) - b 0 • (1 : Matrix V V ℝ) - (b 0 - b 1 - c 1) • M D (dl 1)) := by
    rw [A_sq h, ← M_dl0 h]; ext x y
    simp only [qq, M_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, dl]
    by_cases h0 : D x y = 0
    · simp [h0]
    by_cases h1 : D x y = 1
    · simp [h1]
    by_cases h2 : D x y = 2
    · simp [h2]; ring
    simp [h0, h1, h2]
  have e2 : M D (fun i => qq b c θ₁ θ₂ i * u i) * M D u = KK b c u θ₁ θ₂ • M D u := by
    rw [e]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, AU, Matrix.mul_smul,
      Matrix.one_mul, KK]
    module
  have := congrFun (congrFun e2 z) z'
  simp only [mul_apply, M_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [← this]
  exact sum_congr rfl fun y _ => by rw [h.symm z' y]; ring

/-- The identity contracted with a weight `f`. -/
theorem gram_id (h : Sys D d b c) (hc : ∀ i, 1 ≤ i → i ≤ d → c i ≠ 0) {u : ℕ → ℝ} {θ₁ θ₂ e₁ e₀ : ℝ}
    (hu : ∀ i ≤ d, up b c u i = θ₁ * u i)
    (hs : ∀ i ≤ d, up b c (fun j => u j ^ 2) i = θ₂ * u i ^ 2 + e₁ * u i + e₀) (x : V) (f : V → ℝ) :
    ∑ y, qq b c θ₁ θ₂ (D x y) * (∑ z, f z * u (D z y)) ^ 2
      = KK b c u θ₁ θ₂ * ∑ y, f y * ∑ z, f z * u (D z y) := by
  have e : ∀ y, qq b c θ₁ θ₂ (D x y) * (∑ z, f z * u (D z y)) ^ 2
      = ∑ z, ∑ z', f z * f z' * (qq b c θ₁ θ₂ (D x y) * (u (D z y) * u (D z' y))) := by
    intro y
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun z' _ => by ring
  simp only [e]
  rw [sum_comm]; simp only [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z' _ => ?_
  rw [← mul_sum, const_rows h hc hu hs x z z z', const_value h hu, h.symm z z']; ring

end DRGClassicalAllBeta
end P4

section P5
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

/-- `f` lives on the neighbours of `x`, has sum zero and is a local eigenvector for `η`. -/
structure Loc (D : V → V → ℕ) (x : V) (f : V → ℝ) (η : ℝ) : Prop where
  supp : ∀ z, D x z ≠ 1 → f z = 0
  sum : ∑ z, f z = 0
  eig : ∀ y, D x y = 1 → ∑ z, f z * dl 1 (D z y) = η * f y

/-- On the neighbours of `x` every distance function acts through `η`. -/
theorem Loc.act (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (u : ℕ → ℝ)
    {y : V} (hy : D x y = 1) :
    ∑ z, f z * u (D z y) = ((u 0 - u 2) + (u 1 - u 2) * η) * f y := by
  have e : ∀ z, f z * u (D z y) = u 2 * f z + (u 0 - u 2) * (if y = z then f z else 0)
      + (u 1 - u 2) * (f z * dl 1 (D z y)) := by
    intro z
    by_cases hz : D x z = 1
    · have t := h.tri z x y
      rw [h.symm z x, hz, hy] at t
      by_cases h0 : y = z
      · subst h0; simp [(h.zero y y).2 rfl, dl]; ring
      have : D z y ≠ 0 := fun k => h0 ((h.zero z y).1 k).symm
      rcases (by omega : D z y = 1 ∨ D z y = 2) with k | k
      · simp [h0, dl, k]; ring
      · simp [h0, dl, k]; ring
    · simp [L.supp z hz]
  rw [sum_congr rfl fun z _ => e z]
  simp only [sum_add_distrib, ← mul_sum, L.sum, L.eig y hy, sum_ite_eq, mem_univ, ite_true]
  ring

omit [DecidableEq V] in
theorem Loc.at_x (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (u : ℕ → ℝ) :
    ∑ z, f z * u (D z x) = 0 := by
  have : ∀ z, f z * u (D z x) = u 1 * f z := by
    intro z
    by_cases hz : D x z = 1
    · rw [h.symm z x, hz]; ring
    · simp [L.supp z hz]
  rw [sum_congr rfl fun z _ => this z, ← mul_sum, L.sum, mul_zero]

/-- First-layer part of a product of two contracted columns. -/
theorem Loc.layer1 (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (u w : ℕ → ℝ) :
    ∑ y, dl 1 (D x y) * ((∑ z, f z * u (D z y)) * ∑ z, f z * w (D z y))
      = ((u 0 - u 2) + (u 1 - u 2) * η) * ((w 0 - w 2) + (w 1 - w 2) * η) * ∑ y, f y ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : D x y = 1
  · rw [L.act h u hy, L.act h w hy]; simp [dl, hy]; ring
  · simp [dl, hy, L.supp y hy]

theorem Loc.quad (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (u : ℕ → ℝ) :
    ∑ y, f y * ∑ z, f z * u (D z y) = ((u 0 - u 2) + (u 1 - u 2) * η) * ∑ y, f y ^ 2 := by
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : D x y = 1
  · rw [L.act h u hy]; ring
  · simp [L.supp y hy]

omit [DecidableEq V] in
/-- A full product of contracted columns, through the matrix product. -/
theorem full (h : Sys D d b c) (f : V → ℝ) (u w g : ℕ → ℝ) (e : M D u * M D w = M D g) :
    ∑ y, (∑ z, f z * u (D z y)) * ∑ z, f z * w (D z y) = ∑ y, f y * ∑ z, f z * g (D z y) := by
  have k : ∀ z z', ∑ y, u (D z y) * w (D z' y) = g (D z z') := by
    intro z z'
    have := congrFun (congrFun e z) z'
    simp only [mul_apply, M_apply] at this
    rw [← this]; exact sum_congr rfl fun y _ => by rw [h.symm z' y]
  have e1 : ∀ y, (∑ z, f z * u (D z y)) * ∑ z, f z * w (D z y)
      = ∑ z, ∑ z', f z * f z' * (u (D z y) * w (D z' y)) := by
    intro y
    rw [sum_mul_sum]
    exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  rw [← mul_sum, k, h.symm z' z]; ring

/-- A cosine matrix is positive semidefinite, hence a bound for `η`. -/
theorem Loc.bound (h : Sys D d b c) (hc : ∀ i, 1 ≤ i → i ≤ d → c i ≠ 0) {x : V} {f : V → ℝ} {η θ : ℝ}
    (L : Loc D x f η) {w : ℕ → ℝ} (hw : ∀ i ≤ d, up b c w i = θ * w i) (w0 : w 0 = 1) :
    0 ≤ ((w 0 - w 2) + (w 1 - w 2) * η) * ∑ y, f y ^ 2 := by
  obtain ⟨κ, hκ⟩ := sq_scalar h hc hw
  have κp : 0 < κ := by
    have := congrFun (congrFun hκ x) x
    simp only [mul_apply, M_apply, Matrix.smul_apply, smul_eq_mul, (h.zero x x).2 rfl, w0, mul_one] at this
    rw [← this]
    refine sum_pos' (fun y _ => by rw [h.symm y x]; exact mul_self_nonneg _) ⟨x, mem_univ _, ?_⟩
    simp [(h.zero x x).2 rfl, w0]
  have k := full h f w w (fun i => κ * w i) (by rw [hκ]; rfl)
  have q := L.quad h (fun i => κ * w i)
  beta_reduce at q
  rw [q] at k
  have nn : 0 ≤ ∑ y, (∑ z, f z * w (D z y)) * ∑ z, f z * w (D z y) := sum_nonneg fun y _ => mul_self_nonneg _
  rw [k, show ((κ * w 0 - κ * w 2) + (κ * w 1 - κ * w 2) * η) * ∑ y, f y ^ 2
    = κ * (((w 0 - w 2) + (w 1 - w 2) * η) * ∑ y, f y ^ 2) by ring] at nn
  exact nonneg_of_mul_nonneg_right nn κp

end DRGClassicalAllBeta
end P5
end partA

section partB
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

theorem up_dl0 : up b c (dl 0) = fun m => c 1 * dl 1 m := by
  funext m
  rcases m with _ | _ | m
  · simp [up, dl]
  · simp [up, dl]
  · simp [up, dl]

theorem up_dl (j : ℕ) : up b c (dl (j + 1))
    = fun m => c (j + 2) * dl (j + 2) m + (b 0 - b (j + 1) - c (j + 1)) * dl (j + 1) m + b j * dl j m := by
  funext m
  simp only [up, dl]
  by_cases h1 : m = j + 2
  · subst h1; simp
  by_cases h2 : m = j + 1
  · subst h2
    by_cases h : j = 0 <;> simp [h]
  by_cases h3 : m = j
  · subst h3
    have : ¬ m - 1 = m + 1 := by omega
    simp [this]
  have h4 : ¬ m - 1 = j + 1 := by omega
  simp [h1, h2, h3, h4]

/-- Products of distance matrices are again functions of the distance. -/
theorem prod_closed (h : Sys D d b c) (hc : ∀ i, 1 ≤ i → c i ≠ 0) (f : ℕ → ℝ) (i : ℕ) :
    ∃ g, M D (dl i) * M D f = M D g := by
  have P : ∀ i, (∃ g, M D (dl i) * M D f = M D g) ∧ ∃ g, M D (dl (i + 1)) * M D f = M D g := by
    intro i
    induction i with
    | zero => exact ⟨⟨f, by rw [M_dl0 h, Matrix.one_mul]⟩, ⟨_, A_mul h f⟩⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨g₀, h₀⟩ := ih.1
      obtain ⟨g₁, h₁⟩ := ih.2
      have n : c (i + 2) ≠ 0 := hc _ (by omega)
      have e : c (i + 2) • M D (dl (i + 2)) = M D (dl 1) * M D (dl (i + 1))
          - (b 0 - b (i + 1) - c (i + 1)) • M D (dl (i + 1)) - b i • M D (dl i) := by
        rw [A_mul h, up_dl]; ext x y
        simp only [M_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      refine ⟨fun m => (c (i + 2))⁻¹ * (up b c g₁ m - (b 0 - b (i + 1) - c (i + 1)) * g₁ m - b i * g₀ m), ?_⟩
      have e2 : c (i + 2) • (M D (dl (i + 2)) * M D f)
          = M D (up b c g₁) - (b 0 - b (i + 1) - c (i + 1)) • M D g₁ - b i • M D g₀ := by
        rw [← Matrix.smul_mul, e, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.smul_mul,
          h₀, h₁, A_mul h]
      have e3 := congrArg (fun Z => (c (i + 2))⁻¹ • Z) e2
      simp only [smul_smul, inv_mul_cancel₀ n, one_smul] at e3
      rw [e3]; ext x y
      simp only [M_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (P i).1

/-- Size of the layer at distance `i` from `x`. -/
def nn (D : V → V → ℕ) (x : V) (i : ℕ) : ℝ := ∑ y, dl i (D x y)

omit [DecidableEq V] in
theorem pick (x : V) (f : ℕ → ℝ) (j : ℕ) : ∑ y, f (D x y) * dl j (D x y) = f j * nn D x j := by
  rw [nn, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases k : D x y = j
  · rw [k]
  · simp [dl, k]

omit [DecidableEq V] in
theorem diag (h : Sys D d b c) (x : V) (f g : ℕ → ℝ) :
    (M D f * M D g) x x = ∑ y, f (D x y) * g (D x y) := by
  simp only [mul_apply, M_apply]
  exact sum_congr rfl fun y _ => by rw [h.symm y x]

omit [DecidableEq V] in
theorem M_xx (h : Sys D d b c) (x : V) (g : ℕ → ℝ) : M D g x x = g 0 := by
  rw [M_apply, (h.zero x x).2 rfl]

omit [DecidableEq V] in
/-- The coefficients at distances `0,1,2` of a product of two distance matrices. -/
theorem coef (h : Sys D d b c) (x : V) {i j : ℕ} {g : ℕ → ℝ} (e : M D (dl i) * M D (dl j) = M D g) :
    g 0 = dl i j * nn D x j ∧ up b c g 0 = up b c (dl i) j * nn D x j
      ∧ up b c (up b c g) 0 = up b c (up b c (dl i)) j * nn D x j := by
  have e1 : M D (up b c (dl i)) * M D (dl j) = M D (up b c g) := by
    rw [← A_mul h, Matrix.mul_assoc, e, A_mul h]
  have e2 : M D (up b c (up b c (dl i))) * M D (dl j) = M D (up b c (up b c g)) := by
    rw [← A_mul h, Matrix.mul_assoc, e1, A_mul h]
  refine ⟨?_, ?_, ?_⟩
  · rw [← M_xx h x g, ← e, diag h, pick]
  · rw [← M_xx h x (up b c g), ← e1, diag h, pick]
  · rw [← M_xx h x (up b c (up b c g)), ← e2, diag h, pick]

omit [DecidableEq V] in
theorem adj (h : Sys D d b c) (x : V) (f g : ℕ → ℝ) :
    ∑ y, up b c f (D x y) * g (D x y) = ∑ y, f (D x y) * up b c g (D x y) := by
  have c : M D (up b c f) = M D f * M D (dl 1) := by
    have := congrArg transpose (A_mul h f)
    rw [transpose_mul, M_tr h, M_tr h, M_tr h] at this; exact this.symm
  rw [← diag h, ← diag h, c, Matrix.mul_assoc, A_mul h]

omit [DecidableEq V] in
theorem nn_succ (h : Sys D d b c) (x : V) (i : ℕ) : c (i + 1) * nn D x (i + 1) = b i * nn D x i := by
  have e := adj h x (dl i) (dl (i + 1))
  rw [pick] at e
  have e' : ∑ y, dl i (D x y) * up b c (dl (i + 1)) (D x y) = ∑ y, up b c (dl (i + 1)) (D x y) * dl i (D x y) :=
    sum_congr rfl fun y _ => mul_comm _ _
  rw [e', pick] at e
  have a1 : up b c (dl i) (i + 1) = c (i + 1) := by simp [up, dl, show ¬ i + 1 + 1 = i by omega]
  have a2 : up b c (dl (i + 1)) i = b i := by simp [up_dl, dl]
  rw [a1, a2] at e; exact e

theorem nn_zero (h : Sys D d b c) (x : V) : nn D x 0 = 1 := by simp [nn, dl, h.zero]

/-- Contracted column of a distance function. -/
def cl (D : V → V → ℕ) (f : V → ℝ) (u : ℕ → ℝ) (y : V) : ℝ := ∑ z, f z * u (D z y)

omit [DecidableEq V] in
theorem cl_near (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) {i : ℕ} {y : V}
    (hy : D x y = i + 1) (u : ℕ → ℝ) :
    cl D f u y = (u i - u (i + 1)) * cl D f (dl i) y + (u (i + 2) - u (i + 1)) * cl D f (dl (i + 2)) y := by
  have e : ∀ z, f z * u (D z y) = u (i + 1) * f z + (u i - u (i + 1)) * (f z * dl i (D z y))
      + (u (i + 2) - u (i + 1)) * (f z * dl (i + 2) (D z y)) := by
    intro z
    by_cases hz : D x z = 1
    · have t := h.tri x z y
      have t' := h.tri z x y
      rw [h.symm z x, hz, hy] at t'
      rw [hz, hy] at t
      rcases (by omega : D z y = i ∨ D z y = i + 1 ∨ D z y = i + 2) with k | k | k
      · simp [dl, k]; ring
      · simp [dl, k]; ring
      · simp [dl, k]; ring
    · simp [L.supp z hz]
  unfold cl
  rw [sum_congr rfl fun z _ => e z, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, L.sum]; ring

omit [DecidableEq V] in
theorem cl_far (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) {i : ℕ} {y : V}
    (hy : i + 1 < D x y ∨ D x y + 1 < i) : cl D f (dl i) y = 0 := by
  refine sum_eq_zero fun z _ => ?_
  by_cases hz : D x z = 1
  · have t := h.tri x z y
    have t' := h.tri z x y
    rw [h.symm z x, hz] at t'
    rw [hz] at t
    have : ¬ D z y = i := by omega
    simp [dl, this]
  · simp [L.supp z hz]

/-- `U` at layer `i+1`: the column `D = i` over the layer `i+1`. -/
def Up (D : V → V → ℕ) (x : V) (f : V → ℝ) (i : ℕ) : ℝ := ∑ y, dl (i + 1) (D x y) * (cl D f (dl i) y * cl D f (dl i) y)
/-- `G` at layer `i`: the column `D = i+1` over the layer `i`. -/
def Gp (D : V → V → ℕ) (x : V) (f : V → ℝ) (i : ℕ) : ℝ := ∑ y, dl i (D x y) * (cl D f (dl (i + 1)) y * cl D f (dl (i + 1)) y)
/-- `J` at layer `i+1`. -/
def Jp (D : V → V → ℕ) (x : V) (f : V → ℝ) (i : ℕ) : ℝ := ∑ y, dl (i + 1) (D x y) * (cl D f (dl i) y * cl D f (dl (i + 2)) y)

section
variable (h : Sys D d b c) (hc : ∀ i, 1 ≤ i → c i ≠ 0) (c1 : c 1 = 1) (hb0 : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
  {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η)
include h hc c1 hb0 hb1 L

omit c1 in
/-- Cross term: `J` in closed form at every layer. -/
theorem Jp_eq (i : ℕ) : Jp D x f i = -(c (i + 1) * b (i + 1) * nn D x (i + 1) / (b 0 * b 1)) * (1 + η) * ∑ y, f y ^ 2 := by
  obtain ⟨g, e⟩ := prod_closed h hc (dl (i + 2)) i
  obtain ⟨g0, g1, g2⟩ := coef h x e
  have a0 : dl i (i + 2) = 0 := by simp [dl]
  have a1 : up b c (dl i) (i + 2) = 0 := by simp [up, dl, show ¬ i + 2 + 1 = i by omega]
  have a2 : up b c (up b c (dl i)) (i + 2) = c (i + 2) * c (i + 1) := by
    simp [up, dl, show ¬ i + 1 + 1 = i by omega, show ¬ i + 2 + 1 = i by omega, show ¬ i + 2 + 1 + 1 = i by omega]
  rw [a0, zero_mul] at g0
  rw [a1, zero_mul] at g1
  rw [a2] at g2
  have ns := nn_succ h x (i + 1)
  have G1 : g 1 = 0 := by
    simp only [up, g0] at g1; simp at g1; tauto
  have G2 : b 0 * b 1 * g 2 = c (i + 1) * b (i + 1) * nn D x (i + 1) := by
    simp only [up] at g2; norm_num at g2; rw [G1, g0] at g2
    linear_combination g2 + c (i + 1) * ns
  have k := full h f _ _ _ e
  rw [L.quad h g, g0, G1] at k
  have s : Jp D x f i = ∑ y, (∑ z, f z * dl i (D z y)) * ∑ z, f z * dl (i + 2) (D z y) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : D x y = i + 1
    · simp [dl, hy, cl]
    · have : cl D f (dl i) y * cl D f (dl (i + 2)) y = 0 := by
        rcases lt_or_gt_of_ne hy with q | q
        · rw [cl_far h L (i := i + 2) (Or.inr (by omega)), mul_zero]
        · rw [cl_far h L (i := i) (Or.inl (by omega)), zero_mul]
      rw [this, mul_zero]; exact this.symm
  rw [s, k]
  have : g 2 = c (i + 1) * b (i + 1) * nn D x (i + 1) / (b 0 * b 1) := by
    rw [← G2]; field_simp
  rw [this]; ring

/-- First recurrence: the square of one distance matrix split by layers. -/
theorem recA (i : ℕ) : Gp D x f i + (Up D x f i + 2 * Jp D x f i + Gp D x f (i + 1)) + Up D x f (i + 1)
    = nn D x (i + 1) * (1 + (b 0 - b (i + 1) - c (i + 1)) / b 0 * η
      - ((c (i + 1) * b i + (b 0 - b (i + 1) - c (i + 1)) ^ 2 + b (i + 1) * c (i + 2)) / b 0 - 1
          - (b 0 - b 1 - c 1) * (b 0 - b (i + 1) - c (i + 1)) / b 0) / b 1 * (1 + η)) * ∑ y, f y ^ 2 := by
  obtain ⟨g, e⟩ := prod_closed h hc (dl (i + 1)) (i + 1)
  obtain ⟨g0, g1, g2⟩ := coef h x e
  have a0 : dl (i + 1) (i + 1) = 1 := by simp [dl]
  have a1 : up b c (dl (i + 1)) (i + 1) = b 0 - b (i + 1) - c (i + 1) := by simp [up_dl, dl]
  have a2 : up b c (up b c (dl (i + 1))) (i + 1)
      = c (i + 1) * b i + (b 0 - b (i + 1) - c (i + 1)) ^ 2 + b (i + 1) * c (i + 2) := by
    rw [up_dl]; simp [up, dl, show ¬ i + 1 + 1 = i by omega]; ring
  rw [a0, one_mul] at g0
  rw [a1] at g1
  rw [a2] at g2
  have G1 : g 1 = (b 0 - b (i + 1) - c (i + 1)) / b 0 * nn D x (i + 1) := by
    simp only [up] at g1; field_simp; simp at g1; linear_combination g1
  have G2 : g 2 = ((c (i + 1) * b i + (b 0 - b (i + 1) - c (i + 1)) ^ 2 + b (i + 1) * c (i + 2)) / b 0 - 1
          - (b 0 - b 1 - c 1) * (b 0 - b (i + 1) - c (i + 1)) / b 0) / b 1 * nn D x (i + 1) := by
    simp only [up] at g2; norm_num at g2
    rw [G1, g0, c1] at g2
    rw [c1]; field_simp; field_simp at g2; linear_combination g2
  have k := full h f _ _ _ e
  rw [L.quad h g, g0, G1, G2] at k
  have m : ∀ y, (∑ z, f z * dl (i + 1) (D z y)) * ∑ z, f z * dl (i + 1) (D z y)
      = dl i (D x y) * (cl D f (dl (i + 1)) y * cl D f (dl (i + 1)) y)
      + (dl (i + 1) (D x y) * (cl D f (dl i) y * cl D f (dl i) y)
        + 2 * (dl (i + 1) (D x y) * (cl D f (dl i) y * cl D f (dl (i + 2)) y))
        + dl (i + 1) (D x y) * (cl D f (dl (i + 2)) y * cl D f (dl (i + 2)) y))
      + dl (i + 2) (D x y) * (cl D f (dl (i + 1)) y * cl D f (dl (i + 1)) y) := by
    intro y
    change cl D f (dl (i + 1)) y * cl D f (dl (i + 1)) y = _
    rcases (by omega : D x y = i ∨ D x y = i + 1 ∨ D x y = i + 2 ∨ (i + 1 + 1 < D x y ∨ D x y + 1 < i + 1)) with q | q | q | q
    · simp [dl, q]
    · have : cl D f (dl (i + 1)) y = -cl D f (dl i) y - cl D f (dl (i + 2)) y := by
        rw [cl_near h L q (dl (i + 1))]; simp [dl]; ring
      rw [this]; simp [dl, q]; ring
    · simp [dl, q]
    · have z := cl_far h L (i := i + 1) q
      have q1 : ¬ D x y = i := by omega
      have q2 : ¬ D x y = i + 1 := by omega
      have q3 : ¬ D x y = i + 2 := by omega
      rw [z]; simp [dl, q1, q2, q3]
  rw [sum_congr rfl fun y _ => m y] at k
  simp only [sum_add_distrib, ← mul_sum] at k
  change Gp D x f i + (Up D x f i + 2 * Jp D x f i + Gp D x f (i + 1)) + Up D x f (i + 1) = _ at k
  rw [k]; ring

end

omit [DecidableEq V] in
theorem Gp_zero (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) : Gp D x f 0 = 0 := by
  refine sum_eq_zero fun y _ => ?_
  by_cases k : D x y = 0
  · have : x = y := (h.zero x y).1 k
    subst this
    have : cl D f (dl (0 + 1)) x = 0 := L.at_x h _
    rw [this]; ring
  · simp [dl, k]

theorem Up_zero (h : Sys D d b c) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) : Up D x f 0 = ∑ y, f y ^ 2 := by
  have := L.layer1 h (dl 0) (dl 0)
  simp [dl] at this
  simpa [Up, cl, dl] using this

end DRGClassicalAllBeta
end partB

section partC
open Finset Matrix

namespace DRGClassicalAllBeta

/-- Classical arrays `(d,2,1,B)` with `q = 2^d`, over the reals. -/
noncomputable def bC (q B : ℝ) : ℕ → ℝ := fun i => (q - 2 ^ i) * (B + 1 - 2 ^ i)
noncomputable def cC : ℕ → ℝ := fun i => 2 ^ i * (2 ^ i - 1) / 2
/-- Scaled cosines of the second largest eigenvalue. -/
noncomputable def uC (q B : ℝ) : ℕ → ℝ := fun i => q * (B + 1) / 2 ^ i - q - B

theorem uC_eig (q B : ℝ) (i : ℕ) : up (bC q B) cC (uC q B) i = ((q - 2) * (B - 1) / 2 - 1) * uC q B i := by
  cases i with
  | zero => simp only [up, bC, cC, uC]; norm_num; ring
  | succ i =>
    have hX : (2:ℝ) ^ i ≠ 0 := by positivity
    simp only [up, bC, cC, uC, Nat.add_sub_cancel, pow_succ]
    field_simp; ring

theorem uC_sq (q B : ℝ) (i : ℕ) : up (bC q B) cC (fun j => uC q B j ^ 2) i = ((q - 4) * (B - 3) / 4 - 3) * uC q B i ^ 2
    + (q * (B + 1) * (q + B - 3) / 4) * uC q B i + 3 * B * (q - 1) * (q * (B + 1) / 4) := by
  cases i with
  | zero => simp only [up, bC, cC, uC]; norm_num; ring
  | succ i =>
    have hX : (2:ℝ) ^ i ≠ 0 := by positivity
    simp only [up, bC, cC, uC, Nat.add_sub_cancel, pow_succ]
    field_simp; ring

theorem cC_ne : ∀ i, 1 ≤ i → cC i ≠ 0 := by
  intro i hi
  have : (2:ℝ) ^ 1 ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi
  have h : (0:ℝ) < 2 ^ i * (2 ^ i - 1) / 2 := by
    apply div_pos (mul_pos (by positivity) (by linarith)) (by norm_num)
  exact h.ne'

/-- Uniqueness of a layer sequence: a three-term rule plus the start value determine it. -/
theorem rec2 {b c n X r ρ : ℕ → ℝ} {θ : ℝ} (hc : ∀ i, 1 ≤ i → c i ≠ 0)
    (hn : ∀ i, c (i + 1) * n (i + 1) = b i * n i) (h0 : X 0 = n 0 * r 0)
    (h1 : c 1 * X 1 - θ * X 0 = n 0 * ρ 0) (r1 : b 0 * r 1 - θ * r 0 = ρ 0)
    (hs : ∀ j, c (j + 2) * X (j + 2) + (b 0 - b (j + 1) - c (j + 1) - θ) * X (j + 1) + b j * X j = n (j + 1) * ρ (j + 1))
    (rs : ∀ j, c (j + 1) * r j + (b 0 - b (j + 1) - c (j + 1) - θ) * r (j + 1) + b (j + 1) * r (j + 2) = ρ (j + 1))
    (j : ℕ) : X j = n j * r j := by
  have P : ∀ j, X j = n j * r j ∧ X (j + 1) = n (j + 1) * r (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨h0, mul_left_cancel₀ (hc 1 le_rfl) ?_⟩
      have := hn 0
      rw [zero_add] at this ⊢
      linear_combination h1 + θ * h0 - n 0 * r1 - r 1 * this
    | succ j ih =>
      refine ⟨ih.2, mul_left_cancel₀ (hc (j + 2) (by omega)) ?_⟩
      have e1 := hn j
      have e2 := hn (j + 1)
      linear_combination hs j - (b 0 - b (j + 1) - c (j + 1) - θ) * ih.2 - b j * ih.1 - n (j + 1) * rs j
        + r j * e1 - r (j + 2) * e2
  exact (P j).1

section gen
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

/-- The quadratic kernel acting on a function of the distance. -/
theorem qq_mul (h : Sys D d b c) (θ₁ θ₂ : ℝ) (w : ℕ → ℝ) : M D w * M D (qq b c θ₁ θ₂)
    = M D (fun i => up b c (up b c w) i - (θ₁ + θ₂) * up b c w i + θ₁ * θ₂ * w i) := by
  have Qe : M D (qq b c θ₁ θ₂) = M D (dl 1) * M D (dl 1) - (θ₁ + θ₂) • M D (dl 1) + (θ₁ * θ₂) • (1 : Matrix V V ℝ) := by
    rw [A_sq h, ← M_dl0 h]; ext x y
    simp only [qq, M_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have t : M D w * M D (qq b c θ₁ θ₂) = (M D (qq b c θ₁ θ₂) * M D w)ᵀ := by
    rw [transpose_mul, M_tr h, M_tr h]
  have AA : M D (dl 1) * M D (dl 1) * M D w = M D (up b c (up b c w)) := by rw [Matrix.mul_assoc, A_mul h, A_mul h]
  rw [t, Qe, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, AA, A_mul h, Matrix.one_mul]
  ext x y
  simp only [transpose_apply, M_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h.symm y x]

/-- Second recurrence, summed against an arbitrary function of the distance from `x`. -/
theorem recB (h : Sys D d b c) (hc : ∀ i, 1 ≤ i → c i ≠ 0) {u : ℕ → ℝ} {θ₁ θ₂ e₁ e₀ : ℝ}
    (hu : ∀ i, up b c u i = θ₁ * u i) (hs : ∀ i, up b c (fun j => u j ^ 2) i = θ₂ * u i ^ 2 + e₁ * u i + e₀)
    {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (w : ℕ → ℝ) :
    ∑ y, (up b c (up b c w) (D x y) - (θ₁ + θ₂) * up b c w (D x y) + θ₁ * θ₂ * w (D x y)) * cl D f u y ^ 2
      = (KK b c u θ₁ θ₂ * ((u 0 - u 2) + (u 1 - u 2) * η) * ∑ y, f y ^ 2) * ∑ y, w (D x y) := by
  have g := fun x' => gram_id h (fun i a _ => hc i a) (fun i _ => hu i) (fun i _ => hs i) x' f
  rw [L.quad h u] at g
  have e : ∀ y, (up b c (up b c w) (D x y) - (θ₁ + θ₂) * up b c w (D x y) + θ₁ * θ₂ * w (D x y))
      = ∑ x', w (D x x') * qq b c θ₁ θ₂ (D x' y) := by
    intro y
    have := congrFun (congrFun (qq_mul h θ₁ θ₂ w) x) y
    simp only [mul_apply, M_apply] at this
    exact this.symm
  calc _ = ∑ x', w (D x x') * ∑ y, qq b c θ₁ θ₂ (D x' y) * (∑ z, f z * u (D z y)) ^ 2 := by
        simp only [e, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold cl; ring
    _ = _ := by simp only [g]; rw [← sum_mul]; ring

end gen

section
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {q B : ℝ}

noncomputable def rr (q B η : ℝ) : ℕ → ℝ := fun i => q ^ 2 * (B + 1) ^ 2 * (2 ^ i - 1) * (η + 3)
  * (-B * 2 ^ i * η + B * 2 ^ i * q - 3 * B * 2 ^ i + B * η * q + B * q - 2 ^ i * η * q + 2 ^ i * η - 2 * 2 ^ i * q
      + 3 * 2 ^ i + η * q + q) / (4 * B * (2 ^ i) ^ 2 * (B - 1) * (q - 2) * (q - 1))
noncomputable def ee (q B η : ℝ) : ℕ → ℝ := fun i => q ^ 2 * (B + 1) ^ 2 * (η + 3)
  * (-B * 2 ^ i * η + 3 * B * 2 ^ i * q - 3 * B * 2 ^ i + B * η * q - 2 ^ i * η * q + η * q) / (16 * B * 2 ^ i * (q - 1))

/-- Closed form of the layer sums of the squared first cosine column. -/
theorem Y_eq (h : Sys D d (bC q B) cC) (hq : 2 < q) (hB : 1 < B) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (j : ℕ) :
    ∑ y, dl j (D x y) * cl D f (uC q B) y ^ 2 = nn D x j * (rr q B η j * ∑ y, f y ^ 2) := by
  have q0 : q ≠ 0 := by linarith
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have cc1 : cC 1 = 1 := by simp [cC]; norm_num
  have R := fun w => recB h cC_ne (uC_eig q B) (uC_sq q B) L w
  set F := ∑ y, f y ^ 2
  set θ₁ := (q - 2) * (B - 1) / 2 - 1 with hθ1
  set θ₂ := (q - 4) * (B - 3) / 4 - 3 with hθ2
  have kk : KK (bC q B) cC (uC q B) θ₁ θ₂ * ((uC q B 0 - uC q B 2) + (uC q B 1 - uC q B 2) * η)
      = 3 * q ^ 3 * (B + 1) ^ 3 * (η + 3) / 32 := by
    simp only [KK, bC, cC, uC, hθ1, hθ2]; norm_num; ring
  rw [kk] at R
  let Φ : (ℕ → ℝ) → ℝ := fun w => ∑ y, w (D x y) * cl D f (uC q B) y ^ 2
  have Y0 : Φ (dl 0) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    by_cases k : D x y = 0
    · have : x = y := (h.zero x y).1 k
      subst this
      have : cl D f (uC q B) x = 0 := L.at_x h _
      rw [this]; ring
    · simp [dl, k]
  have Y1 : Φ (dl 1) = (q * (B + 1) / 4) ^ 2 * (η + 3) ^ 2 * F := by
    have := L.layer1 h (uC q B) (uC q B)
    simp only [Φ, sq (cl _ _ _ _)]
    rw [show ∑ y, dl 1 (D x y) * (cl D f (uC q B) y * cl D f (uC q B) y) = _ from this]
    simp only [uC]; norm_num; ring
  have lin3 : ∀ (p₁ p₂ p₃ : ℝ) (w₁ w₂ w₃ : ℕ → ℝ), Φ (fun m => p₁ * w₁ m + p₂ * w₂ m + p₃ * w₃ m)
      = p₁ * Φ w₁ + p₂ * Φ w₂ + p₃ * Φ w₃ := by
    intro p₁ p₂ p₃ w₁ w₂ w₃
    simp only [Φ, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have R' : ∀ w, Φ (up (bC q B) cC (up (bC q B) cC w)) - (θ₁ + θ₂) * Φ (up (bC q B) cC w) + θ₁ * θ₂ * Φ w
      = 3 * q ^ 3 * (B + 1) ^ 3 * (η + 3) / 32 * F * ∑ y, w (D x y) := by
    intro w
    rw [← R w]
    simp only [Φ, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  let E : ℕ → ℝ := fun j => Φ (up (bC q B) cC (dl j)) - θ₂ * Φ (dl j)
  have up1 : ∀ j, Φ (up (bC q B) cC (dl (j + 1))) = cC (j + 2) * Φ (dl (j + 2))
      + (bC q B 0 - bC q B (j + 1) - cC (j + 1)) * Φ (dl (j + 1)) + bC q B j * Φ (dl j) := by
    intro j; rw [up_dl, lin3]
  have up0 : Φ (up (bC q B) cC (dl 0)) = cC 1 * Φ (dl 1) := by
    rw [up_dl0]; simp only [Φ, mul_sum]; exact sum_congr rfl fun y _ => by ring
  have upup1 : ∀ j, Φ (up (bC q B) cC (up (bC q B) cC (dl (j + 1)))) = cC (j + 2) * Φ (up (bC q B) cC (dl (j + 2)))
      + (bC q B 0 - bC q B (j + 1) - cC (j + 1)) * Φ (up (bC q B) cC (dl (j + 1))) + bC q B j * Φ (up (bC q B) cC (dl j)) := by
    intro j
    have F' : up (bC q B) cC (up (bC q B) cC (dl (j + 1))) = fun m => cC (j + 2) * up (bC q B) cC (dl (j + 2)) m
        + (bC q B 0 - bC q B (j + 1) - cC (j + 1)) * up (bC q B) cC (dl (j + 1)) m + bC q B j * up (bC q B) cC (dl j) m := by
      funext m; conv_lhs => rw [up_dl]
      simp only [up]; ring
    exact (congrArg Φ F').trans (lin3 _ _ _ _ _ _)
  have upup0 : Φ (up (bC q B) cC (up (bC q B) cC (dl 0))) = cC 1 * Φ (up (bC q B) cC (dl 1)) := by
    rw [up_dl0]; simp only [Φ, mul_sum]; exact sum_congr rfl fun y _ => by simp only [up]; ring
  have pw : ∀ i : ℕ, (2:ℝ) ^ i ≠ 0 := fun i => by positivity
  have hE : ∀ j, E j = nn D x j * (ee q B η j * F) := by
    refine rec2 (b := bC q B) (θ := θ₁) (ρ := fun _ => 3 * q ^ 3 * (B + 1) ^ 3 * (η + 3) / 32 * F) cC_ne (nn_succ h x) ?_ ?_ ?_ ?_ ?_
    · simp only [E]; rw [up0, Y0, Y1, nn_zero h, cc1]; simp only [ee]; field_simp; ring
    · have := R' (dl 0)
      simp only [E]; rw [upup0] at this
      rw [nn]; linear_combination this + θ₂ * up0
    · simp only [ee, bC, hθ1]; norm_num; field_simp; ring
    · intro j
      have := R' (dl (j + 1))
      simp only [E]; rw [upup1] at this
      rw [nn]; linear_combination this + θ₂ * up1 j
    · intro j
      have := pw j
      simp only [ee, bC, cC, hθ1, pow_succ]; field_simp; ring
  show Φ (dl j) = nn D x j * (rr q B η j * F)
  refine rec2 (X := fun j => Φ (dl j)) (r := fun j => rr q B η j * F) (b := bC q B) (θ := θ₂) (ρ := fun j => ee q B η j * F) cC_ne (nn_succ h x) ?_ ?_ ?_ ?_ ?_ j
  · rw [Y0]; simp [rr]
  · have := hE 0
    simp only [E] at this; rw [up0] at this; exact this
  · simp only [ee, rr, bC, hθ2]; norm_num; field_simp; ring
  · intro j
    have := hE (j + 1)
    simp only [E] at this; rw [up1] at this
    linear_combination this
  · intro j
    have := pw j
    simp only [ee, rr, bC, cC, hθ2, pow_succ]; field_simp; ring

noncomputable def uu (q B η : ℝ) (X : ℝ) : ℝ :=
  ((q - 2) * (B - 1) + (η + 1) * (X / 2 - 1) * (q + B - X - 4 - η)) / ((q - 2) * (B - 1) * ((q - 1) * B))
noncomputable def gg (q B η : ℝ) (X : ℝ) : ℝ := (η + 1) * (X - 1) * (η + 3 - X) / ((q - 2) * (B - 1) * ((q - 1) * B))

theorem Jp_cl (h : Sys D d (bC q B) cC) (hq : 2 < q) (hB : 1 < B) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (i : ℕ) :
    Jp D x f i = -(cC (i + 1) * bC q B (i + 1) * nn D x (i + 1) / ((q - 2) * (B - 1) * ((q - 1) * B))) * (1 + η) * ∑ y, f y ^ 2 := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have b0 : bC q B 0 = (q - 1) * B := by simp [bC]
  have b1 : bC q B 1 = (q - 2) * (B - 1) := by simp only [bC, pow_one]; ring
  rw [Jp_eq h cC_ne (by rw [b0]; positivity) (by rw [b1]; positivity) L, b0, b1,
    mul_comm ((q - 2) * (B - 1))]

/-- **Closed forms of the three layer sums at every distance.** -/
theorem closed (h : Sys D d (bC q B) cC) (hq : 2 < q) (hB : 1 < B) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (i : ℕ) :
    Gp D x f i = nn D x i * bC q B i * gg q B η (2 ^ i) * ∑ y, f y ^ 2 ∧
    Up D x f i = nn D x i * bC q B i * uu q B η (2 ^ (i + 1)) * ∑ y, f y ^ 2 := by
  have q0 : q ≠ 0 := by linarith
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  have b0 : bC q B 0 = (q - 1) * B := by simp [bC]
  have b1 : bC q B 1 = (q - 2) * (B - 1) := by simp only [bC, pow_one]; ring
  have cc1 : cC 1 = 1 := by simp [cC]; norm_num
  have J := Jp_cl h hq hB L
  have RA := recA h cC_ne cc1 (by rw [b0]; positivity) (by rw [b1]; positivity) L
  have Y := Y_eq h hq hB L
  set F := ∑ y, f y ^ 2
  -- the layer sum of the cosine column in terms of the three sums
  have YU : ∀ i, ∑ y, dl (i + 1) (D x y) * cl D f (uC q B) y ^ 2
      = (q * (B + 1) / 2 ^ (i + 1)) ^ 2 * (Up D x f i - Jp D x f i + Gp D x f (i + 1) / 4) := by
    intro i
    have e : ∀ y, dl (i + 1) (D x y) * cl D f (uC q B) y ^ 2 = (q * (B + 1) / 2 ^ (i + 1)) ^ 2 *
        (dl (i + 1) (D x y) * (cl D f (dl i) y * cl D f (dl i) y) - dl (i + 1) (D x y) * (cl D f (dl i) y * cl D f (dl (i + 2)) y)
          + dl (i + 1) (D x y) * (cl D f (dl (i + 2)) y * cl D f (dl (i + 2)) y) / 4) := by
      intro y
      by_cases k : D x y = i + 1
      · rw [cl_near h L k (uC q B)]
        have : (2:ℝ) ^ i ≠ 0 := by positivity
        simp only [uC, pow_succ]; field_simp; ring
      · simp [dl, k]
    rw [sum_congr rfl fun y _ => e y, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_div]; rfl
  induction i with
  | zero =>
    refine ⟨by rw [Gp_zero h L]; simp [gg], ?_⟩
    rw [Up_zero h L, nn_zero h, b0]; simp only [uu]; norm_num; field_simp; ring
  | succ i ih =>
    have hX : (2:ℝ) ^ i ≠ 0 := by positivity
    have ns := nn_succ h x i
    have ns2 := nn_succ h x (i + 1)
    have c0 : cC (i + 1) ≠ 0 := cC_ne _ (by omega)
    have y1 := (YU i).symm.trans (Y (i + 1))
    -- express everything through the size of the layer `i+1`
    have Ui : Up D x f i = nn D x (i + 1) * cC (i + 1) * uu q B η (2 ^ (i + 1)) * F := by
      rw [ih.2]; linear_combination (-(uu q B η (2 ^ (i + 1)) * F)) * ns
    have Gi : Gp D x f i = nn D x (i + 1) * cC (i + 1) * gg q B η (2 ^ i) * F := by
      rw [ih.1]; linear_combination (-(gg q B η (2 ^ i) * F)) * ns
    have G1 : Gp D x f (i + 1) = nn D x (i + 1) * bC q B (i + 1) * gg q B η (2 ^ (i + 1)) * F := by
      have p : (q * (B + 1) / 2 ^ (i + 1)) ^ 2 / 4 ≠ 0 := by positivity
      apply mul_left_cancel₀ p
      rw [Ui, J i] at y1
      have id : (q * (B + 1) / 2 ^ (i + 1)) ^ 2 / 4 * (bC q B (i + 1) * gg q B η (2 ^ (i + 1)))
          = rr q B η (i + 1) - (q * (B + 1) / 2 ^ (i + 1)) ^ 2 * (cC (i + 1) * uu q B η (2 ^ (i + 1))
            + cC (i + 1) * bC q B (i + 1) / ((q - 2) * (B - 1) * ((q - 1) * B)) * (1 + η)) := by
        simp only [rr, gg, uu, bC, cC, pow_succ]; field_simp; ring
      linear_combination y1 + (-nn D x (i + 1) * F) * id
    refine ⟨G1, ?_⟩
    have ra := RA i
    rw [Ui, Gi, G1, J i] at ra
    have id : uu q B η (2 ^ (i + 1 + 1)) * bC q B (i + 1) = (1 + (bC q B 0 - bC q B (i + 1) - cC (i + 1)) / bC q B 0 * η
      - ((cC (i + 1) * bC q B i + (bC q B 0 - bC q B (i + 1) - cC (i + 1)) ^ 2 + bC q B (i + 1) * cC (i + 2)) / bC q B 0 - 1
          - (bC q B 0 - bC q B 1 - cC 1) * (bC q B 0 - bC q B (i + 1) - cC (i + 1)) / bC q B 0) / bC q B 1 * (1 + η))
        - cC (i + 1) * gg q B η (2 ^ i) - cC (i + 1) * uu q B η (2 ^ (i + 1))
        + 2 * (cC (i + 1) * bC q B (i + 1) / ((q - 2) * (B - 1) * ((q - 1) * B)) * (1 + η))
        - bC q B (i + 1) * gg q B η (2 ^ (i + 1)) := by
      rw [b0, b1, cc1]
      simp only [gg, uu, bC, cC, pow_succ]; field_simp; ring
    linear_combination ra + (-nn D x (i + 1) * F) * id

end
end DRGClassicalAllBeta
end partC

section partE
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

omit [DecidableEq V] in
theorem subsum (x : V) (F : V → ℝ) : ∑ z : {z // D x z = 1}, F z = ∑ z, dl 1 (D x z) * F z := by
  rw [← Finset.sum_subtype (univ.filter fun z => D x z = 1) (by simp) F, sum_filter]
  exact sum_congr rfl fun z _ => by by_cases k : D x z = 1 <;> simp [dl, k]

omit [DecidableEq V] in
/-- Local counts through the three-term rule. -/
theorem loc1 (h : Sys D d b c) (x y : V) (f : ℕ → ℝ) : ∑ z, dl 1 (D x z) * f (D z y) = up b c f (D x y) := by
  have := congrFun (congrFun (A_mul h f) x) y
  simpa only [mul_apply, M_apply] using this

omit [DecidableEq V] in
theorem loc_k (h : Sys D d b c) (x : V) : ∑ z, dl 1 (D x z) = b 0 := by
  have := loc1 h x x (fun _ => 1)
  simp only [mul_one, (h.zero x x).2 rfl, up] at this; rw [this]; ring

omit [DecidableEq V] in
theorem loc_a (h : Sys D d b c) {x z : V} (hz : D x z = 1) :
    ∑ w, dl 1 (D x w) * dl 1 (D w z) = b 0 - b 1 - c 1 := by
  rw [loc1 h x z (dl 1), hz]; simp [up, dl]

/-- A resolution of the identity on the neighbours of `x` by local eigenvectors of sum zero. -/
theorem basis (h : Sys D d b c) (hb0 : 0 < b 0) (x : V) : ∃ (g : {z // D x z = 1} → V → ℝ) (ev : {z // D x z = 1} → ℝ),
    (∀ i, Loc D x (g i) (ev i)) ∧
    (∀ z w, D x z = 1 → D x w = 1 → ∑ i, g i z * g i w = (if z = w then 1 else 0) - 1 / b 0) ∧
    ∀ i, ev i ≠ b 0 - b 1 - c 1 → ∑ z, g i z ^ 2 = 1 := by
  set a := b 0 - b 1 - c 1 with ha
  let P : Matrix {z // D x z = 1} {z // D x z = 1} ℝ := Matrix.of fun z w => dl 1 (D z w)
  have hP : P.IsHermitian := by
    ext z w; simp only [P, conjTranspose_apply, Matrix.of_apply, star_trivial]; rw [h.symm]
  set ev := hP.eigenvalues
  let e : {z // D x z = 1} → {z // D x z = 1} → ℝ := fun i => ⇑(hP.eigenvectorBasis i)
  have hg : ∀ i, P *ᵥ e i = ev i • e i := fun i => hP.mulVec_eigenvectorBasis i
  have card : ∑ _z : {z // D x z = 1}, (1:ℝ) = b 0 := by
    have := subsum (D := D) x (fun _ => 1)
    simp only [mul_one, loc_k h] at this; exact this
  have col : ∀ w : {z // D x z = 1}, ∑ z : {z // D x z = 1}, dl 1 (D z w) = a := by
    intro w; rw [subsum x (fun z => dl 1 (D z w)), loc_a h w.2]
  let m : {z // D x z = 1} → ℝ := fun i => (∑ z, e i z) / b 0
  have eg : ∀ i z, ∑ w, dl 1 (D z.1 w.1) * e i w = ev i * e i z := by
    intro i z
    have := congrFun (hg i) z
    simpa [mulVec, dotProduct, P] using this
  have mz : ∀ i, (ev i - a) * m i = 0 := by
    intro i
    have s : ev i * ∑ z, e i z = a * ∑ z, e i z := by
      rw [mul_sum, ← sum_congr rfl fun z _ => eg i z, sum_comm, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_mul, col w]
    simp only [m]; field_simp; linear_combination s
  have on : ∀ z w, ∑ i, e i z * e i w = if z = w then 1 else 0 := by
    intro z w
    have U := (Unitary.mem_iff.1 hP.eigenvectorUnitary.2).2
    have := congrFun (congrFun U z) w
    simp only [mul_apply, star_apply, star_trivial, one_apply] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [hP.eigenvectorUnitary_apply, hP.eigenvectorUnitary_apply]
  have nrm : ∀ i, ∑ z, e i z ^ 2 = 1 := by
    intro i
    have U := (Unitary.mem_iff.1 hP.eigenvectorUnitary.2).1
    have := congrFun (congrFun U i) i
    simp only [mul_apply, star_apply, star_trivial, one_apply, ite_true] at this
    rw [← this]
    exact sum_congr rfl fun z _ => by rw [hP.eigenvectorUnitary_apply, sq]
  let G : {z // D x z = 1} → V → ℝ := fun i z => if k : D x z = 1 then e i ⟨z, k⟩ - m i else 0
  have Gv : ∀ i (z : {z // D x z = 1}), G i z = e i z - m i := fun i z => by simp [G, z.2]
  have Go : ∀ i z, D x z ≠ 1 → G i z = 0 := fun i z k => by simp [G, k]
  have Gs : ∀ i (F : V → ℝ), ∑ z, G i z * F z = ∑ z : {z // D x z = 1}, (e i z - m i) * F z := by
    intro i F
    calc _ = ∑ z, dl 1 (D x z) * (G i z * F z) := sum_congr rfl fun z _ => by
          by_cases k : D x z = 1
          · simp [k, dl]
          · simp [Go i z k]
      _ = ∑ z : {z // D x z = 1}, G i z * F z := (subsum x (fun z => G i z * F z)).symm
      _ = _ := sum_congr rfl fun z _ => by rw [Gv i z]
  have b0 : b 0 ≠ 0 := hb0.ne'
  refine ⟨G, ev, fun i => ⟨Go i, ?_, ?_⟩, ?_, ?_⟩
  · have := Gs i (fun _ => 1)
    simp only [mul_one] at this
    rw [this, sum_sub_distrib, show ∑ _z : {z // D x z = 1}, m i = m i * ∑ _z : {z // D x z = 1}, (1:ℝ) by
      rw [mul_sum]; simp, card]
    simp only [m]; field_simp; ring
  · intro y hy
    rw [Gs i (fun z => dl 1 (D z y))]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [col ⟨y, hy⟩, Gv i ⟨y, hy⟩]
    have := eg i ⟨y, hy⟩
    have t : ∑ z : {z // D x z = 1}, e i z * dl 1 (D z y) = ev i * e i ⟨y, hy⟩ := by
      rw [← this]; exact sum_congr rfl fun z _ => by rw [h.symm z y]; ring
    rw [t]; linear_combination mz i
  · intro z w hz hw
    have e1 : ∀ i, G i z * G i w = e i ⟨z, hz⟩ * e i ⟨w, hw⟩ - (e i ⟨z, hz⟩ * ∑ v, e i v) / b 0
        - ((∑ v, e i v) * e i ⟨w, hw⟩) / b 0 + ((∑ v, e i v) * ∑ v, e i v) / b 0 ^ 2 := by
      intro i; rw [Gv i ⟨z, hz⟩, Gv i ⟨w, hw⟩]; simp only [m]; field_simp; ring
    have s1 : ∀ z, ∑ i, e i z * ∑ v, e i v = 1 := by
      intro z; simp only [mul_sum]; rw [sum_comm]; simp [on]
    have s2 : ∀ z, ∑ i, (∑ v, e i v) * e i z = 1 := by
      intro z; rw [← s1 z]; exact sum_congr rfl fun i _ => mul_comm _ _
    have s3 : ∑ i, (∑ v, e i v) * ∑ v, e i v = b 0 := by
      simp only [sum_mul (s := univ) (f := fun v => e _ v)]; rw [sum_comm]; simp only [s1, card]
    rw [sum_congr rfl fun i _ => e1 i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← sum_div,
      on, s1, s2, s3]
    simp only [Subtype.mk.injEq]; field_simp; ring
  · intro i hi
    have m0 : m i = 0 := (mul_eq_zero.1 (mz i)).resolve_left (sub_ne_zero.2 hi)
    have := Gs i (G i)
    simp only [Gv, m0, sub_zero] at this
    simp only [sq (G _ _)]
    rw [this, ← nrm i]; exact sum_congr rfl fun z _ => by ring

omit [Fintype V] [DecidableEq V] in
theorem dl_sq' (n : ℕ) : dl 1 n * dl 1 n = dl 1 n := by by_cases k : n = 1 <;> simp [dl, k]

/-- Parseval on the neighbours of `x`. -/
theorem parseval {ι : Type*} [Fintype ι] {x : V} {k : ℝ} {g : ι → V → ℝ} {ev : ι → ℝ} (L : ∀ i, Loc D x (g i) (ev i))
    (co : ∀ z w, D x z = 1 → D x w = 1 → ∑ i, g i z * g i w = (if z = w then 1 else 0) - 1 / k) (P Q : V → ℝ) :
    ∑ z, dl 1 (D x z) * (P z * Q z) = ∑ i, (∑ z, g i z * P z) * (∑ z, g i z * Q z)
      + 1 / k * ((∑ z, dl 1 (D x z) * P z) * ∑ z, dl 1 (D x z) * Q z) := by
  have e : ∑ i, (∑ z, g i z * P z) * (∑ z, g i z * Q z)
      = ∑ z, ∑ w, dl 1 (D x z) * dl 1 (D x w) * (P z * Q w) * ((if z = w then 1 else 0) - 1 / k) := by
    simp only [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases hz : D x z = 1
    · by_cases hw : D x w = 1
      · rw [← co z w hz hw, mul_sum]
        exact sum_congr rfl fun i _ => by simp [dl, hz, hw]; ring
      · simp [dl, hw, (L _).supp w hw]
    · simp [dl, hz, (L _).supp z hz]
  rw [e, sum_mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl (g := fun w => if z = w then dl 1 (D x z) * dl 1 (D x w) * (P z * Q w) else 0) fun w _ => by
    split_ifs <;> ring]
  have := dl_sq' (D x z)
  simp only [sum_ite_eq, mem_univ, ite_true]; linear_combination (-(P z * Q z)) * this

end DRGClassicalAllBeta
end partE

section partF
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

/-- A non-increasing sequence of natural size cannot decrease for ever. -/
theorem stop (s : ℕ → ℤ) (h0 : ∀ n, 0 ≤ s n) (h1 : ∀ n, s (n + 1) ≤ s n) : ∃ n, s (n + 1) = s n := by
  by_contra k; push Not at k
  have : ∀ n : ℕ, s n ≤ s 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := lt_of_le_of_ne (h1 n) (k n); push_cast; omega
  have a := this (s 0).toNat.succ
  have b := h0 (s 0).toNat.succ
  have c := h0 0
  push_cast at a; omega

/-- **Integrality of the local eigenvalues** without characteristic polynomials: if every local eigenvalue lies in
`[-3,-1]` or equals the integer `m`, then only `m, -1, -2, -3` occur. The integers `∑ K_n(z,w)²`, `K_n = (L+2)^n (L-m)`,
decrease and must become stationary. -/
theorem integral (h : Sys D d b c) {x : V} {ι : Type*} [Fintype ι] {g : ι → V → ℝ} {ev : ι → ℝ}
    (L : ∀ i, Loc D x (g i) (ev i)) (hb0 : b 0 ≠ 0)
    (co : ∀ z w, D x z = 1 → D x w = 1 → ∑ i, g i z * g i w = (if z = w then 1 else 0) - 1 / b 0)
    (nm : ∀ i, ∑ z, g i z ^ 2 = 1) {m a : ℤ} (ha : (a : ℝ) = b 0 - b 1 - c 1)
    (feas : ∀ i, (-3 ≤ ev i ∧ ev i ≤ -1) ∨ ev i = m) (i : ι) : ev i = m ∨ ev i = -1 ∨ ev i = -2 ∨ ev i = -3 := by
  let P : Matrix {z // D x z = 1} {z // D x z = 1} ℤ := Matrix.of fun z w => if D z.1 w.1 = 1 then 1 else 0
  let K : ℕ → Matrix {z // D x z = 1} {z // D x z = 1} ℤ := fun n => (P + (2:ℤ) • (1 : Matrix _ _ ℤ)) ^ n * (P - m • (1 : Matrix _ _ ℤ))
  have Pc : ∀ z w : {z // D x z = 1}, ((P z w : ℤ) : ℝ) = dl 1 (D z.1 w.1) := by
    intro z w; simp only [P, Matrix.of_apply, dl]; split_ifs <;> simp
  -- left action of `P` on a function on the neighbours
  have act : ∀ (φ : V → ℝ) (μ : ℝ), (∀ w : {z // D x z = 1}, ∑ z : {z // D x z = 1}, φ z * (P z w : ℝ) = μ * φ w) →
      ∀ n (w : {z // D x z = 1}), ∑ z : {z // D x z = 1}, φ z * (K n z w : ℝ) = (μ + 2) ^ n * (μ - m) * φ w := by
    intro φ μ hφ n
    have e0 : ∀ (R : Matrix {z // D x z = 1} {z // D x z = 1} ℤ) (r : ℝ) (k : ℤ),
        (∀ w : {z // D x z = 1}, ∑ z : {z // D x z = 1}, φ z * (R z w : ℝ) = r * φ w) → ∀ w : {z // D x z = 1},
        ∑ z : {z // D x z = 1}, φ z * (((P + k • (1 : Matrix {z // D x z = 1} {z // D x z = 1} ℤ)) * R : Matrix {z // D x z = 1} {z // D x z = 1} ℤ) z w : ℝ) = (μ + k) * r * φ w := by
      intro R r k hR w
      have e : ∀ z : {z // D x z = 1}, φ z * (((P + k • (1 : Matrix {z // D x z = 1} {z // D x z = 1} ℤ)) * R : Matrix {z // D x z = 1} {z // D x z = 1} ℤ) z w : ℝ)
          = ∑ v : {z // D x z = 1}, φ z * (P z v : ℝ) * (R v w : ℝ) + k * (φ z * (R z w : ℝ)) := by
        intro z
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
        push_cast; rw [mul_add, mul_sum]
        congr 1
        · exact sum_congr rfl fun v _ => by ring
        · simp only [smul_eq_mul]; push_cast; ring
      rw [sum_congr rfl fun z _ => e z, sum_add_distrib, sum_comm, ← mul_sum, hR w]
      rw [sum_congr rfl fun v _ => by rw [← sum_mul, hφ v, mul_assoc], ← mul_sum, hR w]; ring
    induction n with
    | zero =>
      intro w
      have q := e0 1 1 (-m) (fun w => by simp [Matrix.one_apply]) w
      simp only [K, pow_zero, Matrix.one_mul]
      rw [Matrix.mul_one] at q
      rw [show P - m • (1 : Matrix {z // D x z = 1} {z // D x z = 1} ℤ) = P + (-m) • 1 by rw [neg_smul, sub_eq_add_neg], q]
      push_cast; ring
    | succ n ih =>
      intro w
      have q := e0 (K n) _ 2 ih w
      have : K (n + 1) = (P + (2:ℤ) • (1 : Matrix _ _ ℤ)) * K n := by simp only [K]; rw [pow_succ', Matrix.mul_assoc]
      rw [this, q]; push_cast; ring
  have a1 : ∀ i n (w : {z // D x z = 1}), ∑ z : {z // D x z = 1}, g i z * (K n z w : ℝ) = (ev i + 2) ^ n * (ev i - m) * g i w := by
    intro i
    refine act (g i) (ev i) fun w => ?_
    rw [← (L i).eig w w.2]
    simp only [Pc]
    rw [subsum x (fun z => g i z * dl 1 (D z w))]
    refine sum_congr rfl fun z _ => ?_
    by_cases k : D x z = 1
    · simp [dl, k]
    · simp [(L i).supp z k]
  have a2 : ∀ n (w : {z // D x z = 1}), ∑ z : {z // D x z = 1}, (K n z w : ℝ) = ((a : ℝ) + 2) ^ n * (a - m) := by
    intro n w
    have := act (fun _ => 1) a (fun w => by
      simp only [Pc, one_mul, mul_one]; rw [subsum x (fun z => dl 1 (D z w)), loc_a h w.2, ha]) n w
    simpa using this
  -- the integers
  let s : ℕ → ℤ := fun n => ∑ w, ∑ z, K n z w ^ 2 - ((a + 2) ^ n * (a - m)) ^ 2
  have sv : ∀ n, (s n : ℝ) = ∑ i, ((ev i + 2) ^ n * (ev i - m)) ^ 2 := by
    intro n
    let R : {z // D x z = 1} → V → ℝ := fun w z => if k : D x z = 1 then (K n ⟨z, k⟩ w : ℝ) else 0
    have Rv : ∀ w z : {z // D x z = 1}, R w z = (K n z w : ℝ) := fun w z => by simp [R, z.2]
    have e : ∀ w : {z // D x z = 1}, ∑ z : {z // D x z = 1}, (K n z w : ℝ) ^ 2
        = ∑ i, ((ev i + 2) ^ n * (ev i - m)) ^ 2 * g i w ^ 2 + 1 / b 0 * (((a : ℝ) + 2) ^ n * (a - m)) ^ 2 := by
      intro w
      have p := parseval L co (R w) (R w)
      rw [← subsum x (fun z => R w z * R w z), ← subsum x (fun z => R w z)] at p
      simp only [Rv, a2] at p
      have t : ∀ i, ∑ z, g i z * R w z = (ev i + 2) ^ n * (ev i - m) * g i w := by
        intro i
        rw [← a1 i n w]
        simp only [← Rv]
        rw [subsum x (fun z => g i z * R w z)]
        refine sum_congr rfl fun z _ => ?_
        by_cases k : D x z = 1
        · simp [dl, k]
        · simp [(L i).supp z k]
      simp only [t] at p
      rw [sum_congr rfl fun z _ => sq ((K n z w : ℝ)), p]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · ring
    have card : ∑ _z : {z // D x z = 1}, (1:ℝ) = b 0 := by
      have := subsum (D := D) x (fun _ => 1)
      simp only [mul_one, loc_k h] at this; exact this
    have ng : ∀ i, ∑ w : {z // D x z = 1}, g i w ^ 2 = 1 := by
      intro i; rw [← nm i, subsum x (fun z => g i z ^ 2)]
      refine sum_congr rfl fun z _ => ?_
      by_cases k : D x z = 1
      · simp [dl, k]
      · simp [(L i).supp z k]
    simp only [s]; push_cast
    rw [sum_congr rfl fun w _ => e w, sum_add_distrib, sum_comm]
    simp only [← mul_sum, ng, mul_one]
    rw [show ∑ _w : {z // D x z = 1}, (((a : ℝ) + 2) ^ n * (a - m)) ^ 2
      = (((a : ℝ) + 2) ^ n * (a - m)) ^ 2 * ∑ _w : {z // D x z = 1}, (1:ℝ) by rw [mul_sum]; simp, card]
    field_simp; ring
  have term : ∀ i n, 0 ≤ ((ev i + 2) ^ n * (ev i - m)) ^ 2 * (1 - (ev i + 2) ^ 2) := by
    intro i n
    rcases feas i with k | k
    · exact mul_nonneg (sq_nonneg _) (by nlinarith [k.1, k.2])
    · rw [k]; simp
  have dif : ∀ n, (s n : ℝ) - s (n + 1) = ∑ i, ((ev i + 2) ^ n * (ev i - m)) ^ 2 * (1 - (ev i + 2) ^ 2) := by
    intro n; rw [sv, sv, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  obtain ⟨n, hn⟩ := stop s (fun n => by
      have : (0:ℝ) ≤ s n := by rw [sv]; exact sum_nonneg fun _ _ => sq_nonneg _
      exact_mod_cast this)
    (fun n => by
      have : (0:ℝ) ≤ (s n : ℝ) - s (n + 1) := by rw [dif]; exact sum_nonneg fun i _ => term i n
      have : (s (n + 1) : ℝ) ≤ s n := by linarith
      exact_mod_cast this)
  have z := dif n
  rw [hn, sub_self] at z
  have := (sum_eq_zero_iff_of_nonneg fun i _ => term i n).1 z.symm i (mem_univ _)
  rcases mul_eq_zero.1 this with k | k
  · rcases mul_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 k) with k | k
    · right; right; left; by_contra q; exact pow_ne_zero n (fun e => q (by linarith) : ev i + 2 ≠ 0) k
    · left; linarith
  · have : (ev i + 1) * (ev i + 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with k | k
    · right; left; linarith
    · right; right; right; linarith

end DRGClassicalAllBeta
end partF

section partG
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ} {b c : ℕ → ℝ}

/-- Number of common neighbours `w` of `x` and `z` with `D w y = i`. -/
def ct (D : V → V → ℕ) (x y : V) (i : ℕ) (z : V) : ℝ := ∑ w, dl 1 (D x w) * dl 1 (D z w) * dl i (D w y)

omit [DecidableEq V] in
theorem ct_int (x y : V) (i : ℕ) (z : V) : ∃ n : ℤ, ct D x y i z = n := by
  refine ⟨∑ w, if D x w = 1 ∧ D z w = 1 ∧ D w y = i then 1 else 0, ?_⟩
  push_cast; unfold ct
  refine sum_congr rfl fun w _ => ?_
  by_cases k1 : D x w = 1 <;> by_cases k2 : D z w = 1 <;> by_cases k3 : D w y = i <;> simp [dl, k1, k2, k3]

omit [DecidableEq V] in
theorem ct_far (h : Sys D d b c) {x y z : V} {i : ℕ} (k : D z y + 1 < i ∨ i + 1 < D z y) : ct D x y i z = 0 := by
  refine sum_eq_zero fun w _ => ?_
  by_cases k2 : D z w = 1
  · have t1 := h.tri z w y
    have t2 := h.tri w z y
    rw [h.symm w z] at t2
    have : ¬ D w y = i := by omega
    simp [dl, this]
  · simp [dl, k2]

theorem gap_int (n p : ℤ) : (0:ℝ) ≤ (n - p) * (n - p - 1) := by
  have : (0:ℤ) ≤ (n - p) * (n - p - 1) := by
    rcases lt_or_ge (n - p) 1 with k | k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact_mod_cast this

omit [DecidableEq V] in
/-- Entrywise inequality on the three regions of a layer: integers on the regions at distance `i` and `i+2`,
a shifted square on the middle region. -/
theorem entry_ineq (h : Sys D d b c) {x y : V} {i : ℕ} (hy : D x y = i + 1) (α s : ℝ) (p r : ℤ) (z : V) :
    0 ≤ dl 1 (D x z) * (α ^ 2 * (ct D x y i z * ct D x y i z - (2 * p + 1) * (dl i (D z y) * ct D x y i z)
        + p * (p + 1) * (dl i (D z y) * dl i (D z y))) + 2 * α * (ct D x y i z * ct D x y (i + 2) z)
      + (ct D x y (i + 2) z * ct D x y (i + 2) z - (2 * r + 1) * (dl (i + 2) (D z y) * ct D x y (i + 2) z)
        + r * (r + 1) * (dl (i + 2) (D z y) * dl (i + 2) (D z y)))
      + 2 * s * (α * (dl i (D z y) * ct D x y i z) + dl (i + 2) (D z y) * ct D x y (i + 2) z)
      - 2 * s * (α * ct D x y i z + ct D x y (i + 2) z)
      + s ^ 2 * (1 - dl i (D z y) - dl (i + 2) (D z y))) := by
  by_cases hz : D x z = 1
  · have t1 := h.tri x z y
    have t2 := h.tri z x y
    rw [h.symm z x, hz, hy] at t2
    rw [hz, hy] at t1
    obtain ⟨n, hn⟩ := ct_int (D := D) x y i z
    obtain ⟨m, hm⟩ := ct_int (D := D) x y (i + 2) z
    have g1 := gap_int n p
    have g2 := gap_int m r
    rcases (by omega : D z y = i ∨ D z y = i + 1 ∨ D z y = i + 2) with k | k | k
    · have := ct_far h (x := x) (i := i + 2) (Or.inl (by omega : D z y + 1 < i + 2))
      rw [this, hn, hz, k]; simp only [dl]
      norm_num
      nlinarith [mul_nonneg (sq_nonneg α) g1]
    · rw [hz, k]; simp only [dl]
      norm_num
      nlinarith [sq_nonneg (α * ct D x y i z + ct D x y (i + 2) z - s)]
    · have := ct_far h (x := x) (i := i) (Or.inr (by omega : i + 1 < D z y))
      rw [this, hm, hz, k]; simp only [dl]
      norm_num
      nlinarith [g2]
  · simp [dl, hz]

omit [DecidableEq V] in
theorem ct_eig {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (y : V) (i : ℕ) :
    ∑ z, f z * ct D x y i z = η * cl D f (dl i) y := by
  simp only [ct, mul_sum]; rw [sum_comm]
  unfold cl; rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases k : D x w = 1
  · have e := L.eig w k
    calc _ = (∑ z, f z * dl 1 (D z w)) * (dl 1 (D x w) * dl i (D w y)) := by
          rw [sum_mul]; exact sum_congr rfl fun z _ => by ring
      _ = _ := by rw [e, k]; simp [dl]
  · simp [dl, k, L.supp w k]

omit [DecidableEq V] in
theorem ct_sum (h : Sys D d b c) (x y : V) (i : ℕ) :
    ∑ z, dl 1 (D x z) * ct D x y i z = (b 0 - b 1 - c 1) * up b c (dl i) (D x y) := by
  rw [← loc1 h x y (dl i), mul_sum]
  simp only [ct, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases k : D x w = 1
  · rw [← loc_a h k, sum_mul]
    exact sum_congr rfl fun z _ => by ring
  · simp [dl, k]

/-- **The sum-of-squares inequality at layer `i+1`.** -/
theorem sos (h : Sys D d b c) {x : V} {ι : Type*} [Fintype ι] {g : ι → V → ℝ} {ev : ι → ℝ}
    (L : ∀ t, Loc D x (g t) (ev t)) (hb0 : b 0 ≠ 0)
    (co : ∀ z w, D x z = 1 → D x w = 1 → ∑ t, g t z * g t w = (if z = w then 1 else 0) - 1 / b 0)
    (i : ℕ) (α s : ℝ) (p r : ℤ) {a C R : ℝ} (ha : b 0 - b 1 - c 1 = a) (hC : c (i + 1) = C) (hR : b (i + 1) = R) :
    0 ≤ ∑ t, (α ^ 2 * ((ev t - p) * (ev t - p - 1)) * Up D x (g t) i + 2 * α * ev t ^ 2 * Jp D x (g t) i
          + (ev t - r) * (ev t - r - 1) * Gp D x (g t) (i + 1) + 2 * s * ev t * (α * Up D x (g t) i + Gp D x (g t) (i + 1)))
      + nn D x (i + 1) / b 0 * (α ^ 2 * ((a - p) * (a - p - 1)) * C ^ 2 + 2 * α * a ^ 2 * C * R + (a - r) * (a - r - 1) * R ^ 2
          + 2 * s * a * (α * C ^ 2 + R ^ 2) - 2 * s * a * b 0 * (α * C + R) + s ^ 2 * b 0 * (b 0 - C - R)) := by
  have col : ∀ y, D x y = i + 1 → 0 ≤ ∑ t, (α ^ 2 * ((ev t - p) * (ev t - p - 1)) * (cl D (g t) (dl i) y * cl D (g t) (dl i) y)
          + 2 * α * ev t ^ 2 * (cl D (g t) (dl i) y * cl D (g t) (dl (i + 2)) y)
          + (ev t - r) * (ev t - r - 1) * (cl D (g t) (dl (i + 2)) y * cl D (g t) (dl (i + 2)) y)
          + 2 * s * ev t * (α * (cl D (g t) (dl i) y * cl D (g t) (dl i) y) + cl D (g t) (dl (i + 2)) y * cl D (g t) (dl (i + 2)) y))
      + 1 / b 0 * (α ^ 2 * ((a - p) * (a - p - 1)) * C ^ 2 + 2 * α * a ^ 2 * C * R + (a - r) * (a - r - 1) * R ^ 2
          + 2 * s * a * (α * C ^ 2 + R ^ 2) - 2 * s * a * b 0 * (α * C + R) + s ^ 2 * b 0 * (b 0 - C - R)) := by
    intro y hy
    have u1 : up b c (dl i) (D x y) = C := by rw [hy, ← hC]; simp [up, dl, show ¬ i + 1 + 1 = i by omega]
    have u2 : up b c (dl (i + 2)) (D x y) = R := by rw [hy, ← hR]; simp [up, dl]
    have S := sum_nonneg fun z (_ : z ∈ univ) => entry_ineq h hy α s p r z
    have P := fun P Q => parseval (D := D) L co P Q
    have W1 := ct_sum h x y i
    have W2 := ct_sum h x y (i + 2)
    have C1 := loc1 h x y (dl i)
    have C2 := loc1 h x y (dl (i + 2))
    rw [ha, u1] at W1; rw [ha, u2] at W2; rw [u1] at C1; rw [u2] at C2
    have E1 := fun t => ct_eig (L t) y i
    have E2 := fun t => ct_eig (L t) y (i + 2)
    have p1 := P (ct D x y i) (ct D x y i)
    have p2 := P (fun z => dl i (D z y)) (ct D x y i)
    have p3 := P (fun z => dl i (D z y)) (fun z => dl i (D z y))
    have p4 := P (ct D x y i) (ct D x y (i + 2))
    have p5 := P (ct D x y (i + 2)) (ct D x y (i + 2))
    have p6 := P (fun z => dl (i + 2) (D z y)) (ct D x y (i + 2))
    have p7 := P (fun z => dl (i + 2) (D z y)) (fun z => dl (i + 2) (D z y))
    beta_reduce at p2 p3 p6 p7
    simp only [E1, E2, W1, W2, C1, C2] at p1 p2 p3 p4 p5 p6 p7
    have e : ∀ z, dl 1 (D x z) * (α ^ 2 * (ct D x y i z * ct D x y i z - (2 * p + 1) * (dl i (D z y) * ct D x y i z)
        + p * (p + 1) * (dl i (D z y) * dl i (D z y))) + 2 * α * (ct D x y i z * ct D x y (i + 2) z)
      + (ct D x y (i + 2) z * ct D x y (i + 2) z - (2 * r + 1) * (dl (i + 2) (D z y) * ct D x y (i + 2) z)
        + r * (r + 1) * (dl (i + 2) (D z y) * dl (i + 2) (D z y)))
      + 2 * s * (α * (dl i (D z y) * ct D x y i z) + dl (i + 2) (D z y) * ct D x y (i + 2) z)
      - 2 * s * (α * ct D x y i z + ct D x y (i + 2) z)
      + s ^ 2 * (1 - dl i (D z y) - dl (i + 2) (D z y)))
      = α ^ 2 * (dl 1 (D x z) * (ct D x y i z * ct D x y i z)) + (2 * s * α - α ^ 2 * (2 * p + 1)) * (dl 1 (D x z) * (dl i (D z y) * ct D x y i z))
        + α ^ 2 * (p * (p + 1)) * (dl 1 (D x z) * (dl i (D z y) * dl i (D z y))) + 2 * α * (dl 1 (D x z) * (ct D x y i z * ct D x y (i + 2) z))
        + dl 1 (D x z) * (ct D x y (i + 2) z * ct D x y (i + 2) z) + (2 * s - (2 * r + 1)) * (dl 1 (D x z) * (dl (i + 2) (D z y) * ct D x y (i + 2) z))
        + r * (r + 1) * (dl 1 (D x z) * (dl (i + 2) (D z y) * dl (i + 2) (D z y)))
        - 2 * s * α * (dl 1 (D x z) * ct D x y i z) - 2 * s * (dl 1 (D x z) * ct D x y (i + 2) z)
        + s ^ 2 * dl 1 (D x z) - s ^ 2 * (dl 1 (D x z) * dl i (D z y)) - s ^ 2 * (dl 1 (D x z) * dl (i + 2) (D z y)) := fun z => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum] at S
    rw [p1, p2, p3, p4, p5, p6, p7, W1, W2, C1, C2, loc_k h x] at S
    refine S.trans_eq ?_
    have t : ∑ t, (α ^ 2 * ((ev t - p) * (ev t - p - 1)) * (cl D (g t) (dl i) y * cl D (g t) (dl i) y)
          + 2 * α * ev t ^ 2 * (cl D (g t) (dl i) y * cl D (g t) (dl (i + 2)) y)
          + (ev t - r) * (ev t - r - 1) * (cl D (g t) (dl (i + 2)) y * cl D (g t) (dl (i + 2)) y)
          + 2 * s * ev t * (α * (cl D (g t) (dl i) y * cl D (g t) (dl i) y) + cl D (g t) (dl (i + 2)) y * cl D (g t) (dl (i + 2)) y))
        = α ^ 2 * (∑ t, ev t * cl D (g t) (dl i) y * (ev t * cl D (g t) (dl i) y))
          + (2 * s * α - α ^ 2 * (2 * p + 1)) * (∑ t, cl D (g t) (dl i) y * (ev t * cl D (g t) (dl i) y))
          + α ^ 2 * (p * (p + 1)) * (∑ t, cl D (g t) (dl i) y * cl D (g t) (dl i) y)
          + 2 * α * (∑ t, ev t * cl D (g t) (dl i) y * (ev t * cl D (g t) (dl (i + 2)) y))
          + (∑ t, ev t * cl D (g t) (dl (i + 2)) y * (ev t * cl D (g t) (dl (i + 2)) y))
          + (2 * s - (2 * r + 1)) * (∑ t, cl D (g t) (dl (i + 2)) y * (ev t * cl D (g t) (dl (i + 2)) y))
          + r * (r + 1) * (∑ t, cl D (g t) (dl (i + 2)) y * cl D (g t) (dl (i + 2)) y) := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun t _ => by ring
    rw [t]
    simp only [show ∀ t j, ∑ z, g t z * dl j (D z y) = cl D (g t) (dl j) y from fun _ _ => rfl]
    field_simp; ring
  set κ := 1 / b 0 * (α ^ 2 * ((a - p) * (a - p - 1)) * C ^ 2 + 2 * α * a ^ 2 * C * R + (a - r) * (a - r - 1) * R ^ 2
          + 2 * s * a * (α * C ^ 2 + R ^ 2) - 2 * s * a * b 0 * (α * C + R) + s ^ 2 * b 0 * (b 0 - C - R)) with hκ
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → V → ℝ, ∀ t y, Q t y = α ^ 2 * ((ev t - p) * (ev t - p - 1)) * (cl D (g t) (dl i) y * cl D (g t) (dl i) y)
          + 2 * α * ev t ^ 2 * (cl D (g t) (dl i) y * cl D (g t) (dl (i + 2)) y)
          + (ev t - r) * (ev t - r - 1) * (cl D (g t) (dl (i + 2)) y * cl D (g t) (dl (i + 2)) y)
          + 2 * s * ev t * (α * (cl D (g t) (dl i) y * cl D (g t) (dl i) y) + cl D (g t) (dl (i + 2)) y * cl D (g t) (dl (i + 2)) y) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hQ] at col
  have T : 0 ≤ ∑ y, dl (i + 1) (D x y) * (∑ t, Q t y + κ) := sum_nonneg fun y _ => by
    by_cases k : D x y = i + 1
    · exact mul_nonneg (by simp [dl, k]) (col y k)
    · simp [dl, k]
  have T2 : ∑ y, dl (i + 1) (D x y) * (∑ t, Q t y + κ) = ∑ t, (∑ y, dl (i + 1) (D x y) * Q t y) + nn D x (i + 1) * κ := by
    simp only [mul_add, sum_add_distrib, mul_sum]; rw [sum_comm, ← sum_mul]; rfl
  rw [T2] at T
  refine T.trans_eq ?_
  have e1 : ∀ t, ∑ y, dl (i + 1) (D x y) * Q t y = α ^ 2 * ((ev t - p) * (ev t - p - 1)) * Up D x (g t) i + 2 * α * ev t ^ 2 * Jp D x (g t) i
          + (ev t - r) * (ev t - r - 1) * Gp D x (g t) (i + 1) + 2 * s * ev t * (α * Up D x (g t) i + Gp D x (g t) (i + 1)) := by
    intro t
    simp only [hQ, Up, Jp, Gp, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  simp only [e1]
  rw [hκ]; ring

end DRGClassicalAllBeta
end partG

section partP
namespace DRGClassicalAllBeta

/-- Region 1 (`l ≥ 4`), upper end `v = 1`. -/
theorem reg1_top {Q y l : ℝ} (hl : 4 ≤ l) (h1 : 2 * y + 4 ≤ Q) (h2 : 7 * Q ≤ 16 * (2 * y + 1)) (hy : 2 ≤ y) :
    0 < l ^ 2 * ((Q - 2 * y - 2) * (l ^ 2 * (-Q ^ 2 + 6 * Q * y + 6 * Q - 8 * y - 8) - l * (5 * Q * y + Q + 2 * y ^ 2 - 2)
      + (Q * y - Q + 2 * y ^ 2 + 4 * y + 2))) := by
  have a : 0 < -Q ^ 2 + 6 * Q * y + 6 * Q - 8 * y - 8 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have b : 5 * Q * y + Q + 2 * y ^ 2 - 2 ≤ 4 * (-Q ^ 2 + 6 * Q * y + 6 * Q - 8 * y - 8) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy)]
  have c : 0 < Q * y - Q + 2 * y ^ 2 + 4 * y + 2 := by nlinarith
  have e : l * (5 * Q * y + Q + 2 * y ^ 2 - 2) ≤ l ^ 2 * (-Q ^ 2 + 6 * Q * y + 6 * Q - 8 * y - 8) := by
    nlinarith [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ l), mul_nonneg (mul_nonneg (by linarith : 0 ≤ l) (sub_nonneg.2 hl)) a.le]
  have : 0 < Q - 2 * y - 2 := by linarith
  have : 0 < l ^ 2 * (-Q ^ 2 + 6 * Q * y + 6 * Q - 8 * y - 8) - l * (5 * Q * y + Q + 2 * y ^ 2 - 2)
      + (Q * y - Q + 2 * y ^ 2 + 4 * y + 2) := by linarith
  positivity

/-- Region 1, lower end `v = 0`. -/
theorem reg1_bot {Q y l : ℝ} (hl : 4 ≤ l) (h1 : 2 * y + 4 ≤ Q) (h2 : 7 * Q ≤ 16 * (2 * y + 1)) (hy : 2 ≤ y) :
    0 < l ^ 4 * ((Q - 2 * y - 2) * (-Q ^ 2 + 6 * Q * y + 2 * Q - 8 * y))
      + l ^ 3 * (Q ^ 3 - 5 * Q ^ 2 * y - 3 * Q ^ 2 + 8 * Q * y ^ 2 + 8 * Q * y + 4 * y ^ 3 - 4 * y ^ 2 + 4 * y + 4)
      - l ^ 2 * (Q ^ 2 * y + Q ^ 2 - 8 * Q * y - 4 * Q + 4 * y ^ 3 + 4 * y ^ 2 + 12 * y + 4) + l * (y ^ 2 * (Q - 2)) := by
  have a : 0 < -Q ^ 2 + 6 * Q * y + 2 * Q - 8 * y := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  obtain ⟨e, rfl⟩ : ∃ e, Q = 2 * y + 4 + e := ⟨Q - (2 * y + 4), by ring⟩
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 := ⟨y - 2, by ring⟩
  have he : 0 ≤ e := by linarith
  have hz : 0 ≤ z := by linarith
  have c3 : 0 < (2 * (z + 2) + 4 + e) ^ 3 - 5 * (2 * (z + 2) + 4 + e) ^ 2 * (z + 2) - 3 * (2 * (z + 2) + 4 + e) ^ 2
      + 8 * (2 * (z + 2) + 4 + e) * (z + 2) ^ 2 + 8 * (2 * (z + 2) + 4 + e) * (z + 2) + 4 * (z + 2) ^ 3 - 4 * (z + 2) ^ 2 + 4 * (z + 2) + 4 := by
    nlinarith [mul_nonneg he hz, mul_nonneg he (sq_nonneg z), mul_nonneg hz (sq_nonneg e), mul_nonneg hz (sq_nonneg (e - z)),
      pow_nonneg he 3, pow_nonneg hz 3, sq_nonneg e, sq_nonneg z]
  have c2 : (2 * (z + 2) + 4 + e) ^ 2 * (z + 2) + (2 * (z + 2) + 4 + e) ^ 2 - 8 * (2 * (z + 2) + 4 + e) * (z + 2) - 4 * (2 * (z + 2) + 4 + e)
      + 4 * (z + 2) ^ 3 + 4 * (z + 2) ^ 2 + 12 * (z + 2) + 4 ≤ 4 * ((2 * (z + 2) + 4 + e) ^ 3 - 5 * (2 * (z + 2) + 4 + e) ^ 2 * (z + 2) - 3 * (2 * (z + 2) + 4 + e) ^ 2
      + 8 * (2 * (z + 2) + 4 + e) * (z + 2) ^ 2 + 8 * (2 * (z + 2) + 4 + e) * (z + 2) + 4 * (z + 2) ^ 3 - 4 * (z + 2) ^ 2 + 4 * (z + 2) + 4) := by
    nlinarith [mul_nonneg he hz, mul_nonneg he (sq_nonneg z), mul_nonneg hz (sq_nonneg e), mul_nonneg hz (sq_nonneg (e - z)),
      pow_nonneg he 3, pow_nonneg hz 3, sq_nonneg e, sq_nonneg z]
  set Q := 2 * (z + 2) + 4 + e
  set y := z + 2
  set C3 := Q ^ 3 - 5 * Q ^ 2 * y - 3 * Q ^ 2 + 8 * Q * y ^ 2 + 8 * Q * y + 4 * y ^ 3 - 4 * y ^ 2 + 4 * y + 4
  have l0 : 0 < l := by linarith
  have t1 : 0 < l ^ 4 * ((Q - 2 * y - 2) * (-Q ^ 2 + 6 * Q * y + 2 * Q - 8 * y)) := by
    have : 0 < Q - 2 * y - 2 := by linarith
    positivity
  have t2 : 0 ≤ l * (y ^ 2 * (Q - 2)) := by
    have : 0 ≤ Q - 2 := by linarith
    positivity
  have t3 : l ^ 2 * (Q ^ 2 * y + Q ^ 2 - 8 * Q * y - 4 * Q + 4 * y ^ 3 + 4 * y ^ 2 + 12 * y + 4) ≤ l ^ 3 * C3 := by
    calc _ ≤ l ^ 2 * (4 * C3) := mul_le_mul_of_nonneg_left c2 (by positivity)
      _ ≤ l ^ 2 * (l * C3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl c3.le) (by positivity)
      _ = _ := by ring
  linarith

/-- Region 2, `4y ≤ q - 4`, `v = 1`. -/
theorem reg20_top {q y : ℝ} (h1 : 7 * q ≤ 32 * (2 * y + 1)) (h2 : 4 * y ≤ q - 4) (hq : 8 ≤ q) (hy : 1 ≤ y) :
    0 < -9 * q ^ 3 + 126 * q ^ 2 * y + 140 * q ^ 2 - 365 * q * y ^ 2 - 1092 * q * y - 688 * q + 98 * y ^ 3 + 1362 * y ^ 2 + 2352 * y + 1088 := by
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (by linarith : 0 ≤ q), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (by linarith : 0 ≤ y),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy)]

/-- Region 2, `4y ≤ q - 4`, lower end `v = 2y/(q-2)`. -/
theorem reg20_bot {q y : ℝ} (h1 : 7 * q ≤ 32 * (2 * y + 1)) (h2 : 4 * y ≤ q - 4) (hy : 2 ≤ y) :
    0 < -4 * q ^ 4 + 61 * q ^ 3 * y + 44 * q ^ 3 - 180 * q ^ 2 * y ^ 2 - 468 * q ^ 2 * y - 168 * q ^ 2 + 48 * q * y ^ 3 + 677 * q * y ^ 2
      + 984 * q * y + 256 * q + 102 * y ^ 3 - 122 * y ^ 2 - 352 * y - 128 := by
  have a := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have q0 : 0 ≤ q := by linarith
  have y0 : 0 ≤ y := by linarith
  nlinarith [mul_nonneg a (mul_nonneg q0 q0), mul_nonneg a (mul_nonneg q0 y0), mul_nonneg a q0, mul_nonneg a y0, a,
    mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy)) q0, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy)) (mul_nonneg q0 q0), mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hy)) (mul_nonneg q0 y0)]

/-- Region 2, `q ≤ 4y`, `5y ≤ 2q - 3`, `v = 1`. The three small cells are evaluated, the rest is one cone. -/
theorem reg21_top {q y : ℝ} (h : q = 8 ∧ y = 2 ∨ q = 16 ∧ y = 4 ∨ q = 16 ∧ y = 5 ∨ 32 ≤ q ∧ q ≤ 4 * y ∧ 5 * y ≤ 2 * q - 3) :
    19 * q ^ 3 - 140 * q ^ 2 * y - 126 * q ^ 2 + 247 * q * y ^ 2 + 724 * q * y + 264 * q - 54 * y ^ 3 - 766 * y ^ 2 - 896 * y - 184 < 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq, h1, h2⟩
  · norm_num
  · norm_num
  · norm_num
  obtain ⟨s, hs⟩ : ∃ s, s = 4 * y - q := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * q - 3 - 5 * y := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have t0 : 0 ≤ t := by linarith
  obtain rfl : q = (5 * s + 4 * t + 12) / 3 := by rw [hs, ht]; ring
  obtain rfl : y = (2 * s + t + 3) / 3 := by linarith
  have w : 0 ≤ 5 * s + 4 * t - 84 := by linarith
  have ww := mul_nonneg w s0
  have wt := mul_nonneg w t0
  have st := mul_nonneg s0 t0
  nlinarith [mul_nonneg ww s0, mul_nonneg ww t0, mul_nonneg wt t0, ww, wt, st, w, mul_nonneg st s0, mul_nonneg st t0]

theorem reg21_bot {q y : ℝ} (h : q = 8 ∧ y = 2 ∨ q = 16 ∧ y = 4 ∨ q = 16 ∧ y = 5 ∨ 32 ≤ q ∧ q ≤ 4 * y ∧ 5 * y ≤ 2 * q - 3) :
    0 < -11 * q ^ 4 + 76 * q ^ 3 * y + 85 * q ^ 3 - 131 * q ^ 2 * y ^ 2 - 460 * q ^ 2 * y - 222 * q ^ 2 + 30 * q * y ^ 3 + 489 * q * y ^ 2
      + 800 * q * y + 236 * q + 42 * y ^ 3 - 262 * y ^ 2 - 392 * y - 88 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hq, h1, h2⟩
  · norm_num
  · norm_num
  · norm_num
  obtain ⟨s, hs⟩ : ∃ s, s = 4 * y - q := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * q - 3 - 5 * y := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have t0 : 0 ≤ t := by linarith
  obtain rfl : q = (5 * s + 4 * t + 12) / 3 := by rw [hs, ht]; ring
  obtain rfl : y = (2 * s + t + 3) / 3 := by linarith
  have w : 0 ≤ 5 * s + 4 * t - 84 := by linarith
  have ws := mul_nonneg w s0
  have wt := mul_nonneg w t0
  have st := mul_nonneg s0 t0
  have s2 := mul_nonneg s0 s0
  have t2 := mul_nonneg t0 t0
  nlinarith [mul_nonneg ws s2, mul_nonneg ws st, mul_nonneg ws t2, mul_nonneg wt t2, mul_nonneg ws s0, mul_nonneg ws t0, mul_nonneg wt t0, ws, wt, st, w,
    mul_nonneg s2 s2, mul_nonneg s2 st, mul_nonneg s2 t2, mul_nonneg st t2, mul_nonneg t2 t2]

/-- Region 2, `2q - 2 ≤ 5y`, `2y + 4 ≤ q`; the common factor `q - 2y - 2` is positive. -/
theorem reg22_top {q y : ℝ} (h1 : 2 * q - 2 ≤ 5 * y) (h2 : 2 * y + 4 ≤ q) :
    17 * q ^ 2 - 50 * q * y - 48 * q + 9 * y ^ 2 + 136 * y - 32 < 0 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

theorem reg22_bot {q y : ℝ} (h1 : 2 * q - 2 ≤ 5 * y) (h2 : 2 * y + 4 ≤ q) :
    9 * q ^ 3 - 26 * q ^ 2 * y - 41 * q ^ 2 + 5 * q * y ^ 2 + 102 * q * y + 32 * q + 7 * y ^ 2 - 80 * y < 0 := by
  have a := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  have q0 : 0 ≤ q := by linarith
  nlinarith [mul_nonneg a q0, a, mul_nonneg (sub_nonneg.2 h2) q0, mul_nonneg (sub_nonneg.2 h1) q0]

/-- An affine function negative at both ends of an interval is negative inside. -/
theorem lin_neg {c₀ c₁ q y v : ℝ} (hq : 2 < q) (h0 : (q - 2) * c₀ + 2 * y * c₁ < 0) (h1 : c₀ + c₁ < 0)
    (v0 : 2 * y ≤ (q - 2) * v) (v1 : v ≤ 1) : c₀ + c₁ * v < 0 := by
  have p : 0 < q - 2 := by linarith
  rcases le_total c₁ 0 with k | k
  · have : (q - 2) * (c₀ + c₁ * v) < 0 := by nlinarith [mul_le_mul_of_nonpos_left v0 k]
    by_contra n
    nlinarith [mul_nonneg p.le (not_lt.1 n)]
  · nlinarith

end DRGClassicalAllBeta
end partP

section partH
namespace DRGClassicalAllBeta

/-- Multiplicities of the four local eigenvalues `B-2, -1, -2, -3` in terms of one parameter `v`. -/
noncomputable def mu1 (q B v : ℝ) : ℝ := ((q - 2) * (q + B - 1) - v * (q - 1) * (q - 2) / (B + 1)) / B
noncomputable def mu2 (q B v : ℝ) : ℝ := (q - 1) * (v * (q - 2) / 2 - (q - 1 - B))
noncomputable def mu3 (q B v : ℝ) : ℝ := (q - 1) * (q - 2) * (1 - v) * (B - 1) / B
noncomputable def mu4 (q B v : ℝ) : ℝ := v * (q - 1) * (q - 2) * (B - 1) / (2 * (B + 1))
/-- Sum of a function over the local spectrum. -/
noncomputable def SS (q B v : ℝ) (F : ℝ → ℝ) : ℝ := mu1 q B v * F (B - 2) + mu2 q B v * F (-1) + mu3 q B v * F (-2) + mu4 q B v * F (-3)

theorem mu_solve {q B m₁ m₂ m₃ m₄ : ℝ} (hq : 2 < q) (hB : 1 < B)
    (e0 : m₁ + m₂ + m₃ + m₄ = (q - 1) * B - 1) (e1 : (B - 2) * m₁ - m₂ - 2 * m₃ - 3 * m₄ = -(q + B - 3))
    (e2 : (B - 2) ^ 2 * m₁ + m₂ + 4 * m₃ + 9 * m₄ = (q - 1) * B * (q + B - 3) - (q + B - 3) ^ 2) :
    ∃ v, m₁ = mu1 q B v ∧ m₂ = mu2 q B v ∧ m₃ = mu3 q B v ∧ m₄ = mu4 q B v := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B + 1 ≠ 0 := by linarith
  have h1 : B * (B + 1) * m₁ + 2 * m₂ = (q - 1) * B * (q + B - 3) - (q + B - 3) ^ 2 - 5 * (q + B - 3) + 6 * ((q - 1) * B - 1) := by
    linear_combination e2 + 5 * e1 + 6 * e0
  refine ⟨2 / (q - 2) * (m₂ / (q - 1) + (q - 1 - B)), ?_⟩
  have a1 : m₁ = mu1 q B (2 / (q - 2) * (m₂ / (q - 1) + (q - 1 - B))) := by
    apply mul_left_cancel₀ (mul_ne_zero B0 B1)
    rw [show B * (B + 1) * m₁ = (q - 1) * B * (q + B - 3) - (q + B - 3) ^ 2 - 5 * (q + B - 3) + 6 * ((q - 1) * B - 1) - 2 * m₂ by linarith]
    unfold mu1; field_simp; ring
  have a2 : m₂ = mu2 q B (2 / (q - 2) * (m₂ / (q - 1) + (q - 1 - B))) := by unfold mu2; field_simp; ring
  have h3 : m₃ = 3 * ((q - 1) * B - 1) - (q + B - 3) - (B + 1) * m₁ - 2 * m₂ := by linear_combination 3 * e0 + e1
  have h4 : m₄ = (q - 1) * B - 1 - m₁ - m₂ - m₃ := by linarith
  have a3 : m₃ = mu3 q B (2 / (q - 2) * (m₂ / (q - 1) + (q - 1 - B))) := by
    rw [h3, a1]; unfold mu1 mu3; field_simp; ring
  refine ⟨a1, a2, a3, ?_⟩
  rw [h4, h3, a1]; unfold mu1 mu4; field_simp; ring

section mom
variable {q B : ℝ} (hq : 2 < q) (hB : 1 < B) (l v : ℝ)
include hq hB

/-- The seven moments of the closed forms over the local spectrum (principal part included). -/
theorem mom_U0 : SS q B v (fun e => uu q B e (2 * l)) + l * (2 * l - 1) / ((q - 1) * B) = 1 := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  unfold SS mu1 mu2 mu3 mu4 uu; field_simp; ring

theorem mom_U1 : SS q B v (fun e => e * uu q B e (2 * l)) + (q + B - 3) * (l * (2 * l - 1)) / ((q - 1) * B)
    = (l - 1) * (q + B - 1 + v) / B := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  unfold SS mu1 mu2 mu3 mu4 uu; field_simp; ring

theorem mom_U2 : SS q B v (fun e => e ^ 2 * uu q B e (2 * l)) + (q + B - 3) ^ 2 * (l * (2 * l - 1)) / ((q - 1) * B)
    = (B ^ 2 * l + 2 * B * l ^ 2 + B * l * q - 6 * B * l + B + 2 * l ^ 2 * q + 2 * l ^ 2 * v - 2 * l ^ 2 - l * q * v - 5 * l * q
        - 5 * l * v + 5 * l + q * v + 3 * q + 3 * v - 3) / B := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  unfold SS mu1 mu2 mu3 mu4 uu; field_simp; ring

theorem mom_J2 : SS q B v (fun e => -(e ^ 2 * (1 + e)) / ((q - 2) * (B - 1) * ((q - 1) * B))) + (q + B - 3) ^ 2 / ((q - 1) * B)
    = (B + q + v - 1) / B := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  unfold SS mu1 mu2 mu3 mu4; field_simp; ring

theorem mom_G0 : SS q B v (fun e => gg q B e (2 * l)) + (q - 2 * l) * (B + 1 - 2 * l) / ((q - 1) * B) = 1 := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  unfold SS mu1 mu2 mu3 mu4 gg; field_simp; ring

theorem mom_G1 : SS q B v (fun e => e * gg q B e (2 * l)) + (q + B - 3) * ((q - 2 * l) * (B + 1 - 2 * l)) / ((q - 1) * B)
    = q + B - 3 - (2 * l - 1) * (q + B - 1 + v) / B := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  unfold SS mu1 mu2 mu3 mu4 gg; field_simp; ring

theorem mom_G2 : SS q B v (fun e => e ^ 2 * gg q B e (2 * l)) + (q + B - 3) ^ 2 * ((q - 2 * l) * (B + 1 - 2 * l)) / ((q - 1) * B)
    = (B ^ 3 - 4 * B ^ 2 * l + 2 * B ^ 2 * q - 4 * B ^ 2 + 4 * B * l ^ 2 - 6 * B * l * q - 2 * B * l * v + 10 * B * l + B * q ^ 2 - 3 * B * q
        + B * v + 3 * B + 4 * l ^ 2 * q + 4 * l ^ 2 * v - 4 * l ^ 2 - 2 * l * q ^ 2 + 8 * l * q + 6 * l * v - 6 * l + q ^ 2 - 5 * q - 4 * v + 4) / B := by
  have q1 : q - 1 ≠ 0 := by linarith
  have q2 : q - 2 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have B2 : B + 1 ≠ 0 := by linarith
  unfold SS mu1 mu2 mu3 mu4 gg; field_simp; ring

end mom
end DRGClassicalAllBeta
end partH

section partI
namespace DRGClassicalAllBeta

/-- The averaged quadratic form of the layer `l`: value of the sum of squares per column. -/
noncomputable def TT (q B l v α s p r : ℝ) : ℝ :=
  α ^ 2 * (l * (2 * l - 1)) * ((B ^ 2 * l + 2 * B * l ^ 2 + B * l * q - 6 * B * l + B + 2 * l ^ 2 * q + 2 * l ^ 2 * v - 2 * l ^ 2 - l * q * v - 5 * l * q
        - 5 * l * v + 5 * l + q * v + 3 * q + 3 * v - 3) / B - (2 * p + 1) * ((l - 1) * (q + B - 1 + v) / B) + p * (p + 1))
  + 2 * α * (l * (2 * l - 1)) * ((q - 2 * l) * (B + 1 - 2 * l)) * ((B + q + v - 1) / B)
  + (q - 2 * l) * (B + 1 - 2 * l) * ((B ^ 3 - 4 * B ^ 2 * l + 2 * B ^ 2 * q - 4 * B ^ 2 + 4 * B * l ^ 2 - 6 * B * l * q - 2 * B * l * v + 10 * B * l + B * q ^ 2 - 3 * B * q
        + B * v + 3 * B + 4 * l ^ 2 * q + 4 * l ^ 2 * v - 4 * l ^ 2 - 2 * l * q ^ 2 + 8 * l * q + 6 * l * v - 6 * l + q ^ 2 - 5 * q - 4 * v + 4) / B
      - (2 * r + 1) * (q + B - 3 - (2 * l - 1) * (q + B - 1 + v) / B) + r * (r + 1))
  - 2 * s * (α * (l * (2 * l - 1)) * (q + B - 3 - (l - 1) * (q + B - 1 + v) / B)
      + (q - 2 * l) * (B + 1 - 2 * l) * ((2 * l - 1) * (q + B - 1 + v) / B))
  + s ^ 2 * ((q - 1) * B - l * (2 * l - 1) - (q - 2 * l) * (B + 1 - 2 * l))

/-- The spectral side of the sum of squares equals `TT`. -/
theorem assemble {q B : ℝ} (hq : 2 < q) (hB : 1 < B) (l v α s p r : ℝ) :
    SS q B v (fun e => α ^ 2 * ((e - p) * (e - p - 1)) * (l * (2 * l - 1) * uu q B e (2 * l))
        + 2 * α * e ^ 2 * (-(l * (2 * l - 1) * ((q - 2 * l) * (B + 1 - 2 * l)) / ((q - 2) * (B - 1) * ((q - 1) * B))) * (1 + e))
        + (e - r) * (e - r - 1) * ((q - 2 * l) * (B + 1 - 2 * l) * gg q B e (2 * l))
        + 2 * s * e * (α * (l * (2 * l - 1) * uu q B e (2 * l)) + (q - 2 * l) * (B + 1 - 2 * l) * gg q B e (2 * l)))
      + 1 / ((q - 1) * B) * (α ^ 2 * ((q + B - 3 - p) * (q + B - 3 - p - 1)) * (l * (2 * l - 1)) ^ 2
          + 2 * α * (q + B - 3) ^ 2 * (l * (2 * l - 1)) * ((q - 2 * l) * (B + 1 - 2 * l))
          + (q + B - 3 - r) * (q + B - 3 - r - 1) * ((q - 2 * l) * (B + 1 - 2 * l)) ^ 2
          + 2 * s * (q + B - 3) * (α * (l * (2 * l - 1)) ^ 2 + ((q - 2 * l) * (B + 1 - 2 * l)) ^ 2)
          - 2 * s * (q + B - 3) * ((q - 1) * B) * (α * (l * (2 * l - 1)) + (q - 2 * l) * (B + 1 - 2 * l))
          + s ^ 2 * ((q - 1) * B) * ((q - 1) * B - l * (2 * l - 1) - (q - 2 * l) * (B + 1 - 2 * l)))
      = TT q B l v α s p r := by
  have q1 : q - 1 ≠ 0 := by linarith
  have B0 : B ≠ 0 := by linarith
  have k0 : 1 / ((q - 1) * B) * ((q - 1) * B) = 1 := by field_simp
  have u0 := mom_U0 hq hB l v
  have u1 := mom_U1 hq hB l v
  have u2 := mom_U2 hq hB l v
  have j2 := mom_J2 hq hB v
  have g0 := mom_G0 hq hB l v
  have g1 := mom_G1 hq hB l v
  have g2 := mom_G2 hq hB l v
  unfold TT
  unfold SS at *
  beta_reduce at *
  generalize uu q B (B - 2) (2 * l) = U1 at *
  generalize uu q B (-1) (2 * l) = U2 at *
  generalize uu q B (-2) (2 * l) = U3 at *
  generalize uu q B (-3) (2 * l) = U4 at *
  generalize gg q B (B - 2) (2 * l) = G1 at *
  generalize gg q B (-1) (2 * l) = G2 at *
  generalize gg q B (-2) (2 * l) = G3 at *
  generalize gg q B (-3) (2 * l) = G4 at *
  generalize mu1 q B v = m1 at *
  generalize mu2 q B v = m2 at *
  generalize mu3 q B v = m3 at *
  generalize mu4 q B v = m4 at *
  linear_combination (α ^ 2 * p * (p + 1) * (l * (2 * l - 1))) * u0 + (2 * s * α - α ^ 2 * (2 * p + 1)) * (l * (2 * l - 1)) * u1
    + α ^ 2 * (l * (2 * l - 1)) * u2 + 2 * α * (l * (2 * l - 1)) * ((q - 2 * l) * (B + 1 - 2 * l)) * j2
    + r * (r + 1) * ((q - 2 * l) * (B + 1 - 2 * l)) * g0 + (2 * s - (2 * r + 1)) * ((q - 2 * l) * (B + 1 - 2 * l)) * g1
    + ((q - 2 * l) * (B + 1 - 2 * l)) * g2
    + (-2 * s * (q + B - 3) * (α * (l * (2 * l - 1)) + (q - 2 * l) * (B + 1 - 2 * l))
        + s ^ 2 * ((q - 1) * B - l * (2 * l - 1) - (q - 2 * l) * (B + 1 - 2 * l))) * k0

end DRGClassicalAllBeta
end partI

section partJ
namespace DRGClassicalAllBeta

/-- Region 1: `q = Q l`, `B = q - 1 - y`; the form is an average of two explicit polynomials. -/
theorem TT_reg1 {Q y l : ℝ} (v : ℝ) (hl : 1 ≤ l) (hB : 0 < Q * l - 1 - y) :
    TT (Q * l) (Q * l - 1 - y) l v (2 * (Q * l - 1 - y + 1 - 2 * l) / (2 * l - 1))
      (2 * (Q * l - 1 - y + 1 - 2 * l) / (2 * l - 1) * (2 * l - 1 / 2) + y) (2 * (l - 1)) (Q * l + (Q * l - 1 - y) - 3 - 2 * (2 * l - 1) - 1)
    = -((1 - v) * (l ^ 4 * ((Q - 2 * y - 2) * (-Q ^ 2 + 6 * Q * y + 2 * Q - 8 * y))
          + l ^ 3 * (Q ^ 3 - 5 * Q ^ 2 * y - 3 * Q ^ 2 + 8 * Q * y ^ 2 + 8 * Q * y + 4 * y ^ 3 - 4 * y ^ 2 + 4 * y + 4)
          - l ^ 2 * (Q ^ 2 * y + Q ^ 2 - 8 * Q * y - 4 * Q + 4 * y ^ 3 + 4 * y ^ 2 + 12 * y + 4) + l * (y ^ 2 * (Q - 2)))
        + v * (l ^ 2 * ((Q - 2 * y - 2) * (l ^ 2 * (-Q ^ 2 + 6 * Q * y + 6 * Q - 8 * y - 8) - l * (5 * Q * y + Q + 2 * y ^ 2 - 2)
          + (Q * y - Q + 2 * y ^ 2 + 4 * y + 2))))) / ((Q * l - 1 - y) * (2 * l - 1)) := by
  have h1 : 2 * l - 1 ≠ 0 := by linarith
  have h2 : Q * l - 1 - y ≠ 0 := hB.ne'
  unfold TT; field_simp; ring

theorem TT_neg1 {Q y l v : ℝ} (hl : 4 ≤ l) (hB : 0 < Q * l - 1 - y) (h1 : 2 * y + 4 ≤ Q) (h2 : 7 * Q ≤ 16 * (2 * y + 1)) (hy : 2 ≤ y)
    (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    TT (Q * l) (Q * l - 1 - y) l v (2 * (Q * l - 1 - y + 1 - 2 * l) / (2 * l - 1))
      (2 * (Q * l - 1 - y + 1 - 2 * l) / (2 * l - 1) * (2 * l - 1 / 2) + y) (2 * (l - 1)) (Q * l + (Q * l - 1 - y) - 3 - 2 * (2 * l - 1) - 1) < 0 := by
  rw [TT_reg1 v (by linarith) hB, neg_div]
  have a := reg1_bot hl h1 h2 hy
  have b := reg1_top hl h1 h2 hy
  have d : 0 < (Q * l - 1 - y) * (2 * l - 1) := mul_pos hB (by linarith)
  refine neg_neg_of_pos (div_pos ?_ d)
  rcases v0.eq_or_lt with e | e
  · rw [← e]; linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) a.le) (mul_pos e b)

/-- The case `B = q - 2`: `y = 1`, `Q = 8`, `v = 1`. -/
theorem TT_neg1' {l : ℝ} (hl : 4 ≤ l) :
    TT (8 * l) (8 * l - 1 - 1) l 1 (2 * (8 * l - 1 - 1 + 1 - 2 * l) / (2 * l - 1))
      (2 * (8 * l - 1 - 1 + 1 - 2 * l) / (2 * l - 1) * (2 * l - 1 / 2) + 1) (2 * (l - 1)) (8 * l + (8 * l - 1 - 1) - 3 - 2 * (2 * l - 1) - 1) < 0 := by
  rw [TT_reg1 1 (by linarith) (by linarith), neg_div]
  refine neg_neg_of_pos (div_pos ?_ (mul_pos (by linarith) (by linarith)))
  have : 0 < l ^ 2 * (16 * l ^ 2 - 48 * l + 8) := mul_pos (by positivity) (by nlinarith)
  linarith

section
variable {q y : ℝ} (v : ℝ) (hB : 0 < q - 1 - y)
include hB

theorem TT_reg20 : TT q (q - 1 - y) 2 v (7 / 10 * (q - 1 - y - 3)) (2 * (7 / 10 * (q - 1 - y - 3)) + q - 4) 2 (q + (q - 1 - y) - 3 - 7)
    = ((24 * q ^ 3 - 372 * q ^ 2 * y - 216 * q ^ 2 + 1092 * q * y ^ 2 + 2472 * q * y + 576 * q - 294 * y ^ 3 - 3486 * y ^ 2 - 3936 * y - 384)
        + (3 * q ^ 3 - 6 * q ^ 2 * y - 204 * q ^ 2 + 3 * q * y ^ 2 + 804 * q * y + 1488 * q - 600 * y ^ 2 - 3120 * y - 2880) * v) / (50 * (q - 1 - y)) := by
  have h2 : q - 1 - y ≠ 0 := hB.ne'
  unfold TT; field_simp; ring

theorem TT_reg21 : TT q (q - 1 - y) 2 v (3 / 4 * (q - 1 - y - 3)) (2 * (3 / 4 * (q - 1 - y - 3)) + q - 5) 2 (q + (q - 1 - y) - 3 - 8)
    = ((22 * q ^ 3 - 146 * q ^ 2 * y - 126 * q ^ 2 + 250 * q * y ^ 2 + 628 * q * y + 192 * q - 54 * y ^ 3 - 670 * y ^ 2 - 488 * y - 88)
        + (-3 * q ^ 3 + 6 * q ^ 2 * y - 3 * q * y ^ 2 + 96 * q * y + 72 * q - 96 * y ^ 2 - 408 * y - 96) * v) / (8 * (q - 1 - y)) := by
  have h2 : q - 1 - y ≠ 0 := hB.ne'
  unfold TT; field_simp; ring

theorem TT_reg22 : TT q (q - 1 - y) 2 v (3 / 4 * (q - 1 - y - 3)) (2 * (3 / 4 * (q - 1 - y - 3)) + q - 6) 2 (q + (q - 1 - y) - 3 - 9)
    = ((54 * q ^ 3 - 258 * q ^ 2 * y - 246 * q ^ 2 + 330 * q * y ^ 2 + 900 * q * y + 192 * q - 54 * y ^ 3 - 774 * y ^ 2 - 288 * y)
        + (-3 * q ^ 3 + 6 * q ^ 2 * y - 3 * q * y ^ 2 + 96 * q * y - 96 * y ^ 2 - 336 * y + 192) * v) / (8 * (q - 1 - y)) := by
  have h2 : q - 1 - y ≠ 0 := hB.ne'
  unfold TT; field_simp; ring

variable {v} (v0 : 2 * y ≤ (q - 2) * v) (v1 : v ≤ 1)
include v0 v1

theorem TT_neg20 (h1 : 7 * q ≤ 32 * (2 * y + 1)) (h2 : 4 * y ≤ q - 4) (hq : 8 ≤ q) (hy : 2 ≤ y) :
    TT q (q - 1 - y) 2 v (7 / 10 * (q - 1 - y - 3)) (2 * (7 / 10 * (q - 1 - y - 3)) + q - 4) 2 (q + (q - 1 - y) - 3 - 7) < 0 := by
  rw [TT_reg20 v hB]
  have a := reg20_top h1 h2 hq (by linarith)
  have b := reg20_bot h1 h2 hy
  exact div_neg_of_neg_of_pos (lin_neg (by linarith) (by linarith) (by linarith) v0 v1) (by linarith)

theorem TT_neg21 (h : q = 8 ∧ y = 2 ∨ q = 16 ∧ y = 4 ∨ q = 16 ∧ y = 5 ∨ 32 ≤ q ∧ q ≤ 4 * y ∧ 5 * y ≤ 2 * q - 3) :
    TT q (q - 1 - y) 2 v (3 / 4 * (q - 1 - y - 3)) (2 * (3 / 4 * (q - 1 - y - 3)) + q - 5) 2 (q + (q - 1 - y) - 3 - 8) < 0 := by
  rw [TT_reg21 v hB]
  have a := reg21_top h
  have b := reg21_bot h
  have hq : 2 < q := by rcases h with h | h | h | h <;> linarith [h.1]
  exact div_neg_of_neg_of_pos (lin_neg hq (by linarith) (by linarith) v0 v1) (by linarith)

theorem TT_neg22 (h1 : 2 * q - 2 ≤ 5 * y) (h2 : 2 * y + 4 ≤ q) :
    TT q (q - 1 - y) 2 v (3 / 4 * (q - 1 - y - 3)) (2 * (3 / 4 * (q - 1 - y - 3)) + q - 6) 2 (q + (q - 1 - y) - 3 - 9) < 0 := by
  rw [TT_reg22 v hB]
  have p : 0 < q - 2 * y - 2 := by linarith
  have a := mul_neg_of_pos_of_neg p (reg22_top h1 h2)
  have b := mul_neg_of_pos_of_neg p (reg22_bot h1 h2)
  have hq : 2 < q := by linarith
  exact div_neg_of_neg_of_pos (lin_neg hq (by linarith) (by linarith) v0 v1) (by linarith)

end

/-- The two small cells with `B = q - 2`. -/
theorem TT_neg_small {q : ℝ} (h : q = 8 ∨ q = 16) :
    TT q (q - 1 - 1) 2 1 (7 / 10 * (q - 1 - 1 - 3)) (2 * (7 / 10 * (q - 1 - 1 - 3)) + q - 4) 2 (q + (q - 1 - 1) - 3 - 7) < 0 := by
  rw [TT_reg20 1 (by rcases h with h | h <;> rw [h] <;> norm_num)]
  rcases h with h | h <;> rw [h] <;> norm_num

end DRGClassicalAllBeta
end partJ

section partK
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ}

section gen
variable {b c : ℕ → ℝ}

/-- The first three traces of the local matrix on vectors of sum zero. -/
theorem traces (h : Sys D d b c) {x : V} {ι : Type*} [Fintype ι] {g : ι → V → ℝ} {ev : ι → ℝ}
    (L : ∀ i, Loc D x (g i) (ev i)) (hb0 : b 0 ≠ 0)
    (co : ∀ z w, D x z = 1 → D x w = 1 → ∑ i, g i z * g i w = (if z = w then 1 else 0) - 1 / b 0)
    (nm : ∀ i, ∑ z, g i z ^ 2 = 1) :
    ∑ _i : ι, (1:ℝ) = b 0 - 1 ∧ ∑ i, ev i = -(b 0 - b 1 - c 1) ∧ ∑ i, ev i ^ 2 = b 0 * (b 0 - b 1 - c 1) - (b 0 - b 1 - c 1) ^ 2 := by
  set a := b 0 - b 1 - c 1 with ha
  have nl : ∀ i, ∑ y, dl 1 (D x y) * g i y ^ 2 = 1 := by
    intro i; rw [← nm i]; refine sum_congr rfl fun y _ => ?_
    by_cases k : D x y = 1
    · simp [dl, k]
    · simp [(L i).supp y k]
  have ex : ∀ (F : ι → ℝ), ∑ i, F i = ∑ y, dl 1 (D x y) * ∑ i, F i * g i y ^ 2 := by
    intro F
    simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc F i = F i * ∑ y, dl 1 (D x y) * g i y ^ 2 := by rw [nl i, mul_one]
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have P := fun y => parseval (D := D) L co (fun z => if z = y then 1 else 0) (fun z => if z = y then 1 else 0)
  have Q := fun y => parseval (D := D) L co (fun z => if z = y then 1 else 0) (fun z => dl 1 (D z y))
  have R := fun y => parseval (D := D) L co (fun z => dl 1 (D z y)) (fun z => dl 1 (D z y))
  have cn : ∀ y (F : V → ℝ), ∑ z, dl 1 (D x z) * ((if z = y then 1 else 0) * F z) = dl 1 (D x y) * F y := by
    intro y F; simp
  have cm : ∀ y (F : V → ℝ), ∑ z, F z * (if z = y then 1 else 0) = F y := by intro y F; simp
  have e0 : ∀ y, dl 1 (D x y) * ∑ i, 1 * g i y ^ 2 = dl 1 (D x y) * (1 - 1 / b 0) := by
    intro y
    by_cases k : D x y = 1
    · have := P y
      simp only [cn, cm, k] at this
      rw [k]; simp only [ite_true] at this
      rw [sum_congr rfl fun i _ => show 1 * g i y ^ 2 = g i y * g i y by ring]
      simp only [dl, ite_true] at this ⊢; linarith
    · simp [dl, k]
  have e1 : ∀ y, dl 1 (D x y) * ∑ i, ev i * g i y ^ 2 = dl 1 (D x y) * (-(a / b 0)) := by
    intro y
    by_cases k : D x y = 1
    · have := Q y
      have q0 : D y y = 0 := (h.zero y y).2 rfl
      rw [loc_a h k] at this
      simp only [cn, cm, k, (L _).eig y k, q0] at this
      rw [k, sum_congr rfl fun i _ => show ev i * g i y ^ 2 = g i y * (ev i * g i y) by ring]
      simp only [dl] at this ⊢; norm_num at this ⊢; rw [div_eq_inv_mul]; linarith
    · simp [dl, k]
  have e2 : ∀ y, dl 1 (D x y) * ∑ i, ev i ^ 2 * g i y ^ 2 = dl 1 (D x y) * (a - a ^ 2 / b 0) := by
    intro y
    by_cases k : D x y = 1
    · have := R y
      have t : ∑ z, dl 1 (D x z) * (dl 1 (D z y) * dl 1 (D z y)) = a := by
        have la : ∑ z, dl 1 (D x z) * dl 1 (D z y) = a := loc_a h k
        rw [← la]; exact sum_congr rfl fun z _ => by rw [dl_sq']
      rw [t, loc_a h k] at this
      simp only [(L _).eig y k] at this
      rw [k, sum_congr rfl fun i _ => show ev i ^ 2 * g i y ^ 2 = ev i * g i y * (ev i * g i y) by ring]
      simp only [dl] at this ⊢; norm_num at this ⊢; rw [div_eq_inv_mul]; linarith
    · simp [dl, k]
  refine ⟨?_, ?_, ?_⟩
  · rw [ex (fun _ => 1), sum_congr rfl fun y _ => e0 y, ← sum_mul, loc_k h]; field_simp
  · rw [ex ev, sum_congr rfl fun y _ => e1 y, ← sum_mul, loc_k h]; field_simp
  · rw [ex (fun i => ev i ^ 2), sum_congr rfl fun y _ => e2 y, ← sum_mul, loc_k h]; field_simp

end gen

/-- Cosines of the least eigenvalue `-(q-1)`. -/
noncomputable def wC (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => -(2 ^ i) / (B + 1 - 2 ^ i) * wC B i

section cls
variable {B : ℝ} (hd : 3 ≤ d) (hB : 2 ^ (d - 1) ≤ B)
include hd hB

theorem gapB {i : ℕ} (hi : i < d) : 0 < B + 1 - 2 ^ i := by
  have : (2:ℝ) ^ i ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem bC_pos {i : ℕ} (hi : i < d) : 0 < bC (2 ^ d) B i :=
  mul_pos (sub_pos.2 (pow_lt_pow_right₀ (by norm_num) hi)) (gapB hd hB hi)

omit hB in
theorem q_ge : (8:ℝ) ≤ 2 ^ d := by
  calc (8:ℝ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd

theorem B_ge : (4:ℝ) ≤ B := by
  calc (4:ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ B := hB

theorem wC_eig (i : ℕ) (hi : i ≤ d) : up (bC (2 ^ d) B) cC (wC B) i = -(2 ^ d - 1) * wC B i := by
  have up1 : bC (2 ^ d) B i * wC B (i + 1) = -(2 ^ i) * (2 ^ d - 2 ^ i) * wC B i := by
    rcases Nat.lt_or_eq_of_le hi with h | h
    · have := (gapB hd hB h).ne'
      simp only [bC, wC]; field_simp
    · subst h; simp [bC]
  cases i with
  | zero =>
    simp only [up, up1]; simp [bC, cC, wC]
  | succ i =>
    have g := (gapB hd hB (Nat.lt_of_succ_le hi)).ne'
    have dn : cC (i + 1) * wC B i = -(2 * 2 ^ i - 1) * (B + 1 - 2 ^ i) * wC B (i + 1) := by
      simp only [cC, wC, pow_succ]; field_simp
    simp only [up, up1, Nat.add_sub_cancel, dn]
    simp only [bC, cC, pow_succ]; ring

variable (h : Sys D d (bC (2 ^ d) B) cC)
include h

theorem nn_pos (x : V) (i : ℕ) (hi : i ≤ d) : 0 < nn D x i := by
  induction i with
  | zero => rw [nn_zero h]; norm_num
  | succ i ih =>
    have e := nn_succ h x i
    have p := mul_pos (bC_pos hd hB (by omega : i < d)) (ih (by omega))
    rw [← e] at p
    have c0 : 0 < cC (i + 1) := by
      have : (2:ℝ) ^ 1 ≤ 2 ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact div_pos (mul_pos (by positivity) (by linarith)) (by norm_num)
    exact (mul_pos_iff_of_pos_left c0).1 p

/-- Feasible local eigenvalues. -/
theorem feas (hBq : B ≤ 2 ^ d - 1) {x : V} {f : V → ℝ} {η : ℝ} (L : Loc D x f η) (F : 0 < ∑ y, f y ^ 2) :
    (-3 ≤ η ∧ η ≤ -1) ∨ η = B - 2 := by
  have q8 := q_ge hd
  have B4 := B_ge hd hB
  have B0 : B ≠ 0 := by linarith
  have B1 : B - 1 ≠ 0 := by linarith
  have q1 : (2:ℝ) ^ d - 1 ≠ 0 := by linarith
  have q2 : (2:ℝ) ^ d - 2 ≠ 0 := by linarith
  have bd := L.bound h (fun i a _ => cC_ne i a) (fun i hi => wC_eig hd hB i hi) rfl
  have up' : η ≤ B - 2 := by
    have := nonneg_of_mul_nonneg_left bd F
    have e : (wC B 0 - wC B 2) + (wC B 1 - wC B 2) * η = (B + 1) * (B - 2 - η) / (B * (B - 1)) := by
      have h1 : B + 1 - 2 ≠ 0 := by intro k; apply B1; linarith
      have h2 : B + 1 - 1 ≠ 0 := by intro k; apply B0; linarith
      simp only [wC, pow_zero, pow_one]; field_simp; ring
    rw [e] at this
    have p : 0 < B * (B - 1) := mul_pos (by linarith) (by linarith)
    have := (div_nonneg_iff.1 this).resolve_right (fun k => absurd k.2 (not_le.2 p))
    have := nonneg_of_mul_nonneg_right this.1 (by linarith : 0 < B + 1)
    linarith
  have c1 := (closed h (by linarith) (by linarith) L 1).2
  have c2 := (closed h (by linarith) (by linarith) L 2).1
  have c3 := Jp_cl h (by linarith) (by linarith) L 1
  have ns := nn_succ h x 1
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun y => dl 2 (D x y) * cl D f (dl 1) y) (fun y => dl 2 (D x y) * cl D f (dl 3) y)
  have d2 : ∀ n, dl 2 n * dl 2 n = dl 2 n := fun n => by by_cases k : n = 2 <;> simp [dl, k]
  have r : ∀ p q : V → ℝ, ∑ y, (dl 2 (D x y) * p y) * (dl 2 (D x y) * q y) = ∑ y, dl 2 (D x y) * (p y * q y) :=
    fun p q => sum_congr rfl fun y _ => by
      rw [show (dl 2 (D x y) * p y) * (dl 2 (D x y) * q y) = (dl 2 (D x y) * dl 2 (D x y)) * (p y * q y) by ring, d2]
  simp only [sq (dl 2 _ * _)] at cs
  rw [r, r, r] at cs
  change Jp D x f 1 ^ 2 ≤ Up D x f 1 * Gp D x f 2 at cs
  norm_num only [Nat.reduceAdd] at ns c1 c2 c3
  have cc2 : cC 2 = 6 := by simp only [cC]; norm_num
  rw [mul_comm (nn D x 1), ← ns] at c1
  rw [c1, c2, c3, cc2] at cs
  have n2 := nn_pos hd hB h x 2 (by omega)
  have b2 := bC_pos hd hB (by omega : 2 < d)
  set F2 := ∑ y, f y ^ 2
  set n := nn D x 2
  set b := bC (2 ^ d) B 2 with hb
  set q : ℝ := 2 ^ d
  have hb' : b = (q - 4) * (B - 3) := by rw [hb]; simp only [bC]; ring
  have U : 0 < ((q - 2) * (B - 1) * ((q - 1) * B)) ^ 2 := by
    have : 0 < q - 2 := by linarith
    have : 0 < q - 1 := by linarith
    have : 0 < B - 1 := by linarith
    have : 0 < B := by linarith
    positivity
  have id : uu q B η 4 * gg q B η 4 - 6 * b * (1 + η) ^ 2 / ((q - 2) * (B - 1) * ((q - 1) * B)) ^ 2
      = -3 * ((η + 1) * (η + 3) * (η - (B - 2)) * (η - (q - 3))) / ((q - 2) * (B - 1) * ((q - 1) * B)) ^ 2 := by
    rw [hb']; simp only [uu, gg]; field_simp; ring
  have k : 0 ≤ 6 * n ^ 2 * b * F2 ^ 2 * (-3 * ((η + 1) * (η + 3) * (η - (B - 2)) * (η - (q - 3))) / ((q - 2) * (B - 1) * ((q - 1) * B)) ^ 2) := by
    rw [← id]
    have e : ∀ W : ℝ, (-(6 * b * n / W) * (1 + η) * F2) ^ 2 = 6 * n ^ 2 * b * F2 ^ 2 * (6 * b * (1 + η) ^ 2 / W ^ 2) := fun W => by ring
    rw [e] at cs; linarith
  have k2 := nonneg_of_mul_nonneg_right k (by positivity)
  have det : (η + 1) * (η + 3) * (η - (B - 2)) * (η - (q - 3)) ≤ 0 := by
    have := (div_nonneg_iff.1 k2).resolve_right (fun k => absurd k.2 (not_le.2 U))
    linarith [this.1]
  by_cases e : η = B - 2
  · exact Or.inr e
  have lt : η < B - 2 := lt_of_le_of_ne up' e
  have k3 : (η + 1) * (η + 3) ≤ 0 := by
    by_contra w
    have := mul_pos (mul_pos (not_le.1 w) (neg_pos.2 (by linarith : η - (B - 2) < 0))) (neg_pos.2 (by linarith : η - (q - 3) < 0))
    linarith
  left; constructor <;> nlinarith

end cls
end DRGClassicalAllBeta
end partK

section partL
open Finset Matrix

namespace DRGClassicalAllBeta
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ}

/-- Everything the arithmetic needs: the multiplicities are natural numbers governed by one parameter `v`, and the averaged
quadratic form is nonnegative at every layer `2 ≤ i+1 ≤ d-1`. -/
theorem package {β : ℤ} (hd : 3 ≤ d) (h1 : 2 ^ (d - 1) ≤ β) (h2 : β ≤ 2 ^ d - 2) (h : Sys D d (bC (2 ^ d) β) cC) (x : V) :
    ∃ (v : ℝ) (m₁ m₂ m₃ : ℕ), (m₁ : ℝ) = mu1 (2 ^ d) β v ∧ (m₂ : ℝ) = mu2 (2 ^ d) β v ∧ (m₃ : ℝ) = mu3 (2 ^ d) β v ∧
      ∀ i, i + 1 < d → ∀ (α s : ℝ) (p r : ℤ), 0 ≤ TT (2 ^ d) β (2 ^ i) v α s p r := by
  have hB : (2:ℝ) ^ (d - 1) ≤ (β : ℝ) := by exact_mod_cast h1
  have hBq : (β : ℝ) ≤ 2 ^ d - 2 := by exact_mod_cast h2
  have q8 := q_ge hd
  have B4 := B_ge hd hB
  obtain ⟨B, hBe⟩ : ∃ B : ℝ, B = β := ⟨_, rfl⟩
  rw [← hBe] at h hB hBq B4 ⊢
  have b0 : bC (2 ^ d) B 0 = (2 ^ d - 1) * B := by simp [bC]
  have b1 : bC (2 ^ d) B 1 = (2 ^ d - 2) * (B - 1) := by simp only [bC, pow_one]; ring
  have c1 : cC 1 = 1 := by simp [cC]; norm_num
  have ha : bC (2 ^ d) B 0 - bC (2 ^ d) B 1 - cC 1 = 2 ^ d + B - 3 := by rw [b0, b1, c1]; ring
  have k0 : 0 < bC (2 ^ d) B 0 := bC_pos hd hB (by omega)
  obtain ⟨g, ev, L, co, nm⟩ := basis h k0 x
  rw [ha] at nm
  have fe := fun t => feas hd hB h (by linarith) (L t)
  have small : ∀ t, ev t = 2 ^ d + B - 3 → ∀ z, g t z = 0 := by
    intro t ht z
    by_contra k
    have F : 0 < ∑ y, g t y ^ 2 := lt_of_lt_of_le (by positivity) (single_le_sum (f := fun y => g t y ^ 2) (fun y _ => sq_nonneg _) (mem_univ z))
    rcases fe t F with q | q
    · linarith [q.2]
    · linarith
  -- keep the eigenvectors that are not principal
  let ι := {t : {z // D x z = 1} // ev t ≠ 2 ^ d + B - 3}
  have L' : ∀ t : ι, Loc D x (g t.1) (ev t.1) := fun t => L t.1
  have co' : ∀ z w, D x z = 1 → D x w = 1 → ∑ t : ι, g t.1 z * g t.1 w = (if z = w then 1 else 0) - 1 / bC (2 ^ d) B 0 := by
    intro z w hz hw
    rw [← co z w hz hw, ← Finset.sum_subtype (univ.filter fun t => ev t ≠ 2 ^ d + B - 3) (by simp) (fun t => g t z * g t w), sum_filter]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with k
    · rfl
    · rw [small t (not_ne_iff.1 k) z]; ring
  have nm' : ∀ t : ι, ∑ z, g t.1 z ^ 2 = 1 := fun t => nm t.1 t.2
  have int := integral h L' k0.ne' co' nm' (m := β - 2) (a := 2 ^ d + β - 3) (by rw [ha, hBe]; push_cast; ring)
    (fun t => (fe t.1 (by rw [nm' t]; norm_num)).imp id fun k => by rw [k, hBe]; push_cast; ring)
  have ev4 : ∀ t : ι, ev t.1 = B - 2 ∨ ev t.1 = -1 ∨ ev t.1 = -2 ∨ ev t.1 = -3 := fun t =>
    (int t).imp (fun k => by rw [k, hBe]; push_cast; ring) id
  obtain ⟨tr0, tr1, tr2⟩ := traces h L' k0.ne' co' nm'
  -- counting
  let m : ℝ → ℕ := fun e => (univ.filter fun t : ι => ev t.1 = e).card
  have cnt : ∀ F : ℝ → ℝ, ∑ t : ι, F (ev t.1) = m (B - 2) * F (B - 2) + m (-1) * F (-1) + m (-2) * F (-2) + m (-3) * F (-3) := by
    intro F
    have e : ∀ t : ι, F (ev t.1) = (if ev t.1 = B - 2 then F (B - 2) else 0) + (if ev t.1 = -1 then F (-1) else 0)
        + (if ev t.1 = -2 then F (-2) else 0) + (if ev t.1 = -3 then F (-3) else 0) := by
      intro t
      have n1 : ¬ (-1 : ℝ) = B - 2 := by intro k; linarith
      have n2 : ¬ (-2 : ℝ) = B - 2 := by intro k; linarith
      have n3 : ¬ (-3 : ℝ) = B - 2 := by intro k; linarith
      rcases ev4 t with k | k | k | k
      · have a1 : ¬ B - 2 = -1 := fun k => n1 k.symm
        have a2 : ¬ B - 2 = -2 := fun k => n2 k.symm
        have a3 : ¬ B - 2 = -3 := fun k => n3 k.symm
        simp [k, a1, a2, a3]
      · rw [k]; norm_num [n1]
      · rw [k]; norm_num [n2]
      · rw [k]; norm_num [n3]
    rw [sum_congr rfl fun t _ => e t]
    simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have t0 := cnt fun _ => 1
  have t1 := cnt fun e => e
  have t2 := cnt fun e => e ^ 2
  beta_reduce at t0 t1 t2
  rw [tr0, b0] at t0
  rw [tr1, ha] at t1
  rw [tr2, ha, b0] at t2
  obtain ⟨v, e1, e2, e3, e4⟩ := mu_solve (q := 2 ^ d) (B := B) (m₁ := m (B - 2)) (m₂ := m (-1)) (m₃ := m (-2)) (m₄ := m (-3))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨v, _, _, _, e1, e2, e3, fun i hi α s p r => ?_⟩
  have S := sos h L' k0.ne' co' i α s p r ha rfl rfl
  have n0 := nn_pos hd hB h x (i + 1) (by omega)
  have ns := nn_succ h x i
  have X : (2:ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have eC : cC (i + 1) = 2 ^ i * (2 * 2 ^ i - 1) := by simp only [cC]; rw [X]; ring
  have eR : bC (2 ^ d) B (i + 1) = (2 ^ d - 2 * 2 ^ i) * (B + 1 - 2 * 2 ^ i) := by simp only [bC]; rw [X]
  have U := fun t : ι => (closed h (by linarith) (by linarith) (L' t) i).2
  have G := fun t : ι => (closed h (by linarith) (by linarith) (L' t) (i + 1)).1
  have J := fun t : ι => Jp_cl h (by linarith) (by linarith) (L' t) i
  simp only [nm', mul_one] at U G J
  rw [mul_comm (nn D x i), ← ns] at U
  simp only [U, G, J, eC, eR, X, b0] at S
  have AS := assemble (q := 2 ^ d) (B := B) (by linarith) (by linarith) (2 ^ i) v α s p r
  rw [← AS]
  unfold SS
  rw [← e1, ← e2, ← e3, ← e4]
  have c := cnt fun e => α ^ 2 * ((e - p) * (e - p - 1)) * (2 ^ i * (2 * 2 ^ i - 1) * uu (2 ^ d) B e (2 * 2 ^ i))
        + 2 * α * e ^ 2 * (-(2 ^ i * (2 * 2 ^ i - 1) * ((2 ^ d - 2 * 2 ^ i) * (B + 1 - 2 * 2 ^ i)) / ((2 ^ d - 2) * (B - 1) * ((2 ^ d - 1) * B))) * (1 + e))
        + (e - r) * (e - r - 1) * ((2 ^ d - 2 * 2 ^ i) * (B + 1 - 2 * 2 ^ i) * gg (2 ^ d) B e (2 * 2 ^ i))
        + 2 * s * e * (α * (2 ^ i * (2 * 2 ^ i - 1) * uu (2 ^ d) B e (2 * 2 ^ i)) + (2 ^ d - 2 * 2 ^ i) * (B + 1 - 2 * 2 ^ i) * gg (2 ^ d) B e (2 * 2 ^ i))
  beta_reduce at c ⊢
  rw [← c]
  refine nonneg_of_mul_nonneg_right (a := nn D x (i + 1)) (S.trans_eq ?_) n0
  refine Eq.trans ?_ (mul_add _ _ _).symm
  rw [mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_) ?_
  · ring
  · ring

end DRGClassicalAllBeta
end partL

section partD
open Finset

namespace DRGClassicalAllBeta

theorem Sys.congr {V : Type*} [Fintype V] {D : V → V → ℕ} {d : ℕ} {b c b' c' : ℕ → ℝ} (h : Sys D d b c)
    (hb : ∀ i ≤ d, b i = b' i) (hc : ∀ i ≤ d, c i = c' i) : Sys D d b' c' :=
  ⟨h.symm, h.zero, h.le, h.tri, fun f x y => by
    rw [h.step, hb _ (h.le x y), hc _ (h.le x y), hb 0 (Nat.zero_le d)]⟩

/-- Gaussian number `[i]_b = 1 + b + ... + b^(i-1)`. -/
def gauss (b : ℤ) (i : ℕ) : ℤ := ∑ j ∈ range i, b ^ j

/-- `G` is a distance-regular graph with classical parameters `(d, b, α, β)`. -/
def HasClassicalParameters {V : Type*} (G : SimpleGraph V) (d : ℕ) (b α β : ℤ) : Prop :=
  ∃ B C : ℕ → ℕ, IsDRG G d B C ∧
    (∀ i ≤ d, (B i : ℤ) = (gauss b d - gauss b i) * (β - α * gauss b i)) ∧
    ∀ i ≤ d, (C i : ℤ) = gauss b i * (1 + α * gauss b (i - 1))

theorem gauss_two (i : ℕ) : gauss 2 i = 2 ^ i - 1 := by
  induction i with
  | zero => simp [gauss]
  | succ i ih => rw [gauss, sum_range_succ, ← gauss, ih, pow_succ]; ring

/-- The complete tripartite graph `K_{3,3,3}`. -/
def K333 : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem K333_dist (p q : Fin 3 × Fin 3) :
    K333.dist p q = if p = q then 0 else if p.1 = q.1 then 2 else 1 := by
  split_ifs with h1 h2
  · subst h1; simp
  · obtain ⟨r, hr⟩ : ∃ r : Fin 3 × Fin 3, p.1 ≠ r.1 := by
      obtain ⟨a, ha⟩ : ∃ a : Fin 3, p.1 ≠ a := by generalize p.1 = s; revert s; decide
      exact ⟨(a, 0), ha⟩
    have a : K333.Adj p r := hr
    have b : K333.Adj r q := by show r.1 ≠ q.1; rw [← h2]; exact hr.symm
    have le := SimpleGraph.dist_le (.cons a (.cons b .nil))
    have rc : K333.Reachable p q := a.reachable.trans b.reachable
    have pos := rc.pos_dist_of_ne h1
    have n1 : K333.dist p q ≠ 1 := fun k => (SimpleGraph.dist_eq_one_iff_adj.1 k) h2
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at le
    omega
  · exact SimpleGraph.dist_eq_one_iff_adj.2 h2

/-- Positive control: the same definition is satisfied at `d = 2`, so `3 ≤ d` cannot be dropped from the bound `β ≤ 2^d - 2`. -/
theorem control_d2 : HasClassicalParameters K333 2 2 1 (2 ^ 2 - 2) := by
  have cn : K333.Connected := by
    have : Nonempty (Fin 3 × Fin 3) := ⟨(0, 0)⟩
    refine ⟨fun p q => ?_⟩
    by_cases h : p = q
    · subst h; exact .refl _
    · refine SimpleGraph.Reachable.of_dist_ne_zero ?_
      rw [K333_dist, ite_eq_right h]; split_ifs <;> norm_num
  refine ⟨fun i => [6, 2].getD i 0, fun i => [0, 1, 6].getD i 0, ⟨cn, ?_, ⟨(0, 0), (0, 1), ?_⟩, ?_, ?_⟩, by decide, by decide⟩
  · intro x y; rw [K333_dist]; split_ifs <;> norm_num
  · rw [K333_dist]; decide
  · intro x y
    simp only [K333_dist, show ∀ p q, K333.Adj p q ↔ p.1 ≠ q.1 from fun _ _ => Iff.rfl]
    rw [Set.ncard_eq_toFinset_card']
    revert x y; decide
  · intro x y
    simp only [K333_dist, show ∀ p q, K333.Adj p q ↔ p.1 ≠ q.1 from fun _ _ => Iff.rfl]
    rw [Set.ncard_eq_toFinset_card']
    revert x y; decide


end DRGClassicalAllBeta
end partD

section partM
open Finset

namespace DRGClassicalAllBeta

/-- A power of two in the window `8(2y+1) < 7·2^j ≤ 16(2y+1)`. -/
theorem window {d : ℕ} {y : ℤ} (hd : 3 ≤ d) (hy : 2 ≤ y) (h : 32 * (2 * y + 1) < 7 * 2 ^ d) :
    ∃ j, 3 ≤ j ∧ j ≤ d - 2 ∧ 8 * (2 * y + 1) < 7 * 2 ^ j ∧ 7 * 2 ^ j ≤ 16 * (2 * y + 1) := by
  classical
  have ex : ∃ j : ℕ, 8 * (2 * y + 1) < 7 * 2 ^ j := by
    refine ⟨d - 2, ?_⟩
    have : (2:ℤ) ^ d = 4 * 2 ^ (d - 2) := by
      conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
      ring
    omega
  have hj := Nat.find_spec ex
  have le : Nat.find ex ≤ d - 2 := Nat.find_min' ex (by
    have : (2:ℤ) ^ d = 4 * 2 ^ (d - 2) := by
      conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
      ring
    omega)
  have ge : 3 ≤ Nat.find ex := by
    by_contra k
    have : (2:ℤ) ^ Nat.find ex ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; omega
  refine ⟨Nat.find ex, ge, le, hj, ?_⟩
  have m := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
  have : (2:ℤ) ^ Nat.find ex = 2 * 2 ^ (Nat.find ex - 1) := by
    conv_lhs => rw [show Nat.find ex = (Nat.find ex - 1) + 1 by omega, pow_succ]
    ring
  omega

section
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → ℕ} {d : ℕ}

theorem core {β : ℤ} (hd : 3 ≤ d) (h1 : 2 ^ (d - 1) ≤ β) (h2 : β ≤ 2 ^ d - 2) (h : Sys D d (bC (2 ^ d) β) cC) (x : V) : False := by
  obtain ⟨v, m₁, m₂, m₃, e1, e2, e3, pos⟩ := package hd h1 h2 h x
  have hB : (2:ℝ) ^ (d - 1) ≤ (β : ℝ) := by exact_mod_cast h1
  have q8 := q_ge hd
  have B4 := B_ge hd hB
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = 2 ^ d - 1 - β := ⟨_, rfl⟩
  have hY : (y : ℝ) = 2 ^ d - 1 - β := by rw [hy]; push_cast; ring
  have hβ : (β : ℝ) = 2 ^ d - 1 - y := by rw [hY]; ring
  have half : (2:ℤ) ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  have oct : (2:ℤ) ^ d = 8 * 2 ^ (d - 3) := by
    conv_lhs => rw [show d = (d - 3) + 3 by omega, pow_add]
    ring
  have oct1 : (1:ℤ) ≤ 2 ^ (d - 3) := one_le_pow₀ (by norm_num)
  -- the interval of the parameter
  have v0 : 2 * (y : ℝ) ≤ (2 ^ d - 2) * v := by
    have : 0 ≤ mu2 (2 ^ d) β v := by rw [← e2]; positivity
    have := nonneg_of_mul_nonneg_right (by simpa only [mu2] using this) (by linarith : (0:ℝ) < 2 ^ d - 1)
    rw [hY]; linarith
  have v1 : v ≤ 1 := by
    have : 0 ≤ mu3 (2 ^ d) β v := by rw [← e3]; positivity
    by_contra k
    have : mu3 (2 ^ d) β v < 0 := by
      have p : 0 < ((2:ℝ) ^ d - 1) * (2 ^ d - 2) * (v - 1) * (β - 1) / β :=
        div_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)) (by linarith)
      have : mu3 (2 ^ d) β v = -(((2:ℝ) ^ d - 1) * (2 ^ d - 2) * (v - 1) * (β - 1) / β) := by unfold mu3; ring
      linarith
    linarith
  have hBp : 0 < (2:ℝ) ^ d - 1 - y := by rw [← hβ]; linarith
  rcases h1.eq_or_lt with eq | gt
  · -- `β = 2^(d-1)`: the multiplicity of the largest local eigenvalue is not an integer
    have q2 : (2:ℝ) ^ d = 2 * β := by exact_mod_cast (by rw [← eq]; exact half : (2:ℤ) ^ d = 2 * β)
    have v2 : v = 1 := by
      refine le_antisymm v1 ?_
      rw [hY, q2] at v0
      by_contra k
      nlinarith [mul_pos (by linarith : (0:ℝ) < 2 * β - 2) (by linarith : 0 < 1 - v)]
    have r : (m₁ : ℝ) * (β + 1) = 6 * β * (β - 1) := by
      rw [e1, v2, q2]; unfold mu1
      have : (β : ℝ) ≠ 0 := by linarith
      have : (β : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    have rz : (m₁ : ℤ) * (β + 1) = 6 * β * (β - 1) := by exact_mod_cast r
    have dv : (β + 1) * (m₁ - 6 * β + 12) = 12 := by linear_combination rz
    rw [← eq] at dv
    rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with k | k | k
    · subst k; norm_num at dv; omega
    · subst k; norm_num at dv; omega
    · have : (2:ℤ) ^ 4 ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have := Int.le_of_dvd (by norm_num) (Dvd.intro _ dv)
      norm_num at *; omega
  have hy2 : 2 * y + 4 ≤ 2 ^ d := by omega
  -- layer 2
  have two : ∀ (α s : ℝ) (e : ℤ), 0 ≤ TT (2 ^ d) (2 ^ d - 1 - y) 2 v α s 2 (2 ^ d + (2 ^ d - 1 - y) - 3 - e) := by
    intro α s e
    have P := pos 1 (by omega) α s 2 (2 ^ d + β - 3 - e)
    rw [pow_one, show (((2:ℤ) ^ d + β - 3 - e : ℤ) : ℝ) = 2 ^ d + (β : ℝ) - 3 - e by push_cast; ring, hβ] at P
    exact_mod_cast P
  rcases (by omega : y = 1 ∨ 2 ≤ y) with y1 | y2
  · -- `β = 2^d - 2`: integrality of the same multiplicity gives `v = 1`
    have Y1 : (y : ℝ) = 1 := by rw [y1]; norm_num
    rw [Y1] at v0 hβ two hBp
    have r : v = ((2 * 2 ^ d - 3 - m₁ : ℤ) : ℝ) := by
      push_cast; rw [e1, hβ]; unfold mu1
      have : (2:ℝ) ^ d - 1 - 1 ≠ 0 := by linarith
      have : (2:ℝ) ^ d - 1 - 1 + 1 ≠ 0 := by linarith
      field_simp; ring
    have v2 : v = 1 := by
      have a : (2 * 2 ^ d - 3 - m₁ : ℤ) ≤ 1 := by rw [r] at v1; exact_mod_cast v1
      have b : (0:ℤ) < 2 * 2 ^ d - 3 - m₁ := by
        have : 0 < v := by
          by_contra k
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ d - 2) (by linarith : 0 ≤ -v)]
        rw [r] at this; exact_mod_cast this
      rw [r]; exact_mod_cast (by omega : (2 * 2 ^ d - 3 - m₁ : ℤ) = 1)
    rw [v2] at two pos
    by_cases small : d = 3 ∨ d = 4
    · have q : (2:ℝ) ^ d = 8 ∨ (2:ℝ) ^ d = 16 := small.imp (fun k => by rw [k]; norm_num) (fun k => by rw [k]; norm_num)
      have := two (7 / 10 * (2 ^ d - 1 - 1 - 3)) (2 * (7 / 10 * (2 ^ d - 1 - 1 - 3)) + 2 ^ d - 4) 7
      exact absurd this (not_le.2 (by exact_mod_cast TT_neg_small q))
    · have l4 : (4:ℝ) ≤ 2 ^ (d - 3) := by
        calc (4:ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (d - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have q : (2:ℝ) ^ d = 8 * 2 ^ (d - 3) := by exact_mod_cast oct
      have N := TT_neg1' l4
      have P := pos (d - 3) (by omega) (2 * (8 * 2 ^ (d - 3) - 1 - 1 + 1 - 2 * 2 ^ (d - 3)) / (2 * 2 ^ (d - 3) - 1))
        (2 * (8 * 2 ^ (d - 3) - 1 - 1 + 1 - 2 * 2 ^ (d - 3)) / (2 * 2 ^ (d - 3) - 1) * (2 * 2 ^ (d - 3) - 1 / 2) + 1)
        (2 * (2 ^ (d - 3) - 1)) (2 ^ d + β - 3 - 2 * (2 * 2 ^ (d - 3) - 1) - 1)
      push_cast at P
      rw [hβ, q] at P
      exact absurd P (not_le.2 N)
  by_cases big : 7 * 2 ^ d ≤ 32 * (2 * y + 1)
  · have big' : 7 * (2:ℝ) ^ d ≤ 32 * (2 * y + 1) := by exact_mod_cast big
    have y2' : (2:ℝ) ≤ y := by exact_mod_cast y2
    by_cases r0 : 4 * y ≤ 2 ^ d - 1
    · have r0' : 4 * (y:ℝ) ≤ 2 ^ d - 4 := by exact_mod_cast (by omega : 4 * y ≤ 2 ^ d - 4)
      have := two (7 / 10 * (2 ^ d - 1 - y - 3)) (2 * (7 / 10 * (2 ^ d - 1 - y - 3)) + 2 ^ d - 4) 7
      exact absurd this (not_le.2 (by exact_mod_cast TT_neg20 hBp v0 v1 big' r0' q8 y2'))
    by_cases r1 : 5 * y ≤ 2 * 2 ^ d - 3
    · have c : (2:ℝ) ^ d = 8 ∧ (y:ℝ) = 2 ∨ (2:ℝ) ^ d = 16 ∧ (y:ℝ) = 4 ∨ (2:ℝ) ^ d = 16 ∧ (y:ℝ) = 5
          ∨ 32 ≤ (2:ℝ) ^ d ∧ (2:ℝ) ^ d ≤ 4 * y ∧ 5 * (y:ℝ) ≤ 2 * 2 ^ d - 3 := by
        rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with k | k | k
        · left; subst k; norm_num at r0 r1 hy2 ⊢; exact_mod_cast (by omega : y = 2)
        · subst k; norm_num at r0 r1 hy2 ⊢
          rcases (by omega : y = 4 ∨ y = 5) with k | k
          · left; exact_mod_cast k
          · right; exact_mod_cast k
        · right; right; right
          refine ⟨?_, by exact_mod_cast (by omega : 2 ^ d ≤ 4 * y), by exact_mod_cast r1⟩
          calc (32:ℝ) = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) k
      have := two (3 / 4 * (2 ^ d - 1 - y - 3)) (2 * (3 / 4 * (2 ^ d - 1 - y - 3)) + 2 ^ d - 5) 8
      exact absurd this (not_le.2 (by exact_mod_cast TT_neg21 hBp v0 v1 c))
    · have a : 2 * (2:ℝ) ^ d - 2 ≤ 5 * y := by exact_mod_cast (by omega : 2 * 2 ^ d - 2 ≤ 5 * y)
      have b : 2 * (y:ℝ) + 4 ≤ 2 ^ d := by exact_mod_cast hy2
      have := two (3 / 4 * (2 ^ d - 1 - y - 3)) (2 * (3 / 4 * (2 ^ d - 1 - y - 3)) + 2 ^ d - 6) 9
      exact absurd this (not_le.2 (by exact_mod_cast TT_neg22 hBp v0 v1 a b))
  · -- farther layers
    obtain ⟨j, j3, jd, w1, w2⟩ := window hd y2 (by omega)
    have spl : (2:ℤ) ^ d = 2 ^ j * 2 ^ (d - j) := by rw [← pow_add]; congr 1; omega
    have ev : (2:ℤ) ^ j = 8 * 2 ^ (j - 3) := by
      conv_lhs => rw [show j = (j - 3) + 3 by omega, pow_add]
      ring
    have ev1 : (1:ℤ) ≤ 2 ^ (j - 3) := one_le_pow₀ (by norm_num)
    have Q2 : 2 * (y:ℝ) + 4 ≤ 2 ^ j := by exact_mod_cast (by omega : 2 * y + 4 ≤ 2 ^ j)
    have w2' : 7 * (2:ℝ) ^ j ≤ 16 * (2 * y + 1) := by exact_mod_cast w2
    have y2' : (2:ℝ) ≤ y := by exact_mod_cast y2
    have l4 : (4:ℝ) ≤ 2 ^ (d - j) := by
      calc (4:ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have q : (2:ℝ) ^ d = 2 ^ j * 2 ^ (d - j) := by exact_mod_cast spl
    have v00 : 0 ≤ v := by
      by_contra k
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ d - 2) (by linarith : 0 ≤ -v)]
    rw [q] at hBp
    have N := TT_neg1 l4 hBp Q2 w2' y2' v00 v1
    have P := pos (d - j) (by omega) (2 * (2 ^ j * 2 ^ (d - j) - 1 - y + 1 - 2 * 2 ^ (d - j)) / (2 * 2 ^ (d - j) - 1))
      (2 * (2 ^ j * 2 ^ (d - j) - 1 - y + 1 - 2 * 2 ^ (d - j)) / (2 * 2 ^ (d - j) - 1) * (2 * 2 ^ (d - j) - 1 / 2) + y)
      (2 * (2 ^ (d - j) - 1)) (2 ^ d + β - 3 - 2 * (2 * 2 ^ (d - j) - 1) - 1)
    push_cast at P
    rw [hβ, q] at P
    exact absurd P (not_le.2 N)

end

/-- A graph with classical parameters `(d,2,1,β)`, `d ≥ 2`, has `β ≥ 2^(d-1)`. -/
theorem beta_low {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ} {β : ℤ} (hd : 2 ≤ d) (H : HasClassicalParameters G d 2 1 β) :
    2 ^ (d - 1) ≤ β := by
  obtain ⟨B, C, h, hB, hC⟩ := H
  obtain ⟨x, y, hxy⟩ := h.diam_eq
  have cd := hC d le_rfl
  rw [gauss_two, gauss_two] at cd
  have p1 : (1:ℤ) ≤ 2 ^ (d - 1) := one_le_pow₀ (by norm_num)
  have half : (2:ℤ) ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  have c0 : 0 < C d := by
    have : (0:ℤ) < C d := by rw [cd]; exact mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hc := h.hc x y
  rw [hxy] at hc
  obtain ⟨z, hz, hz'⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hc]; exact c0.ne')
  have hb := h.hb x z
  have b0 : 0 < B (d - 1) := by
    rw [show G.dist x z = d - 1 by omega] at hb
    rw [← hb]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨y, hz.symm, by omega⟩
  have bd := hB (d - 1) (by omega)
  rw [gauss_two, gauss_two] at bd
  have : (0:ℤ) < (2 ^ d - 1 - (2 ^ (d - 1) - 1)) * (β - 1 * (2 ^ (d - 1) - 1)) := by rw [← bd]; exact_mod_cast b0
  have := (mul_pos_iff_of_pos_left (by omega)).1 this
  omega

/-- **Main theorem, integer form.** No finite distance-regular graph has classical parameters `(d,2,1,β)` with `d ≥ 3` and
`β ≤ 2^d - 2`. -/
theorem no_drg_classical_int {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ} {β : ℤ} (hd : 3 ≤ d) (hβ : β ≤ 2 ^ d - 2) :
    ¬ HasClassicalParameters G d 2 1 β := by
  classical
  intro H
  have low := beta_low G (by omega) H
  obtain ⟨B, C, h, hB, hC⟩ := H
  have := Fintype.ofFinite V
  have S : Sys (fun x y => G.dist x y) d (bC (2 ^ d) β) cC := h.sys.congr
    (fun i hi => by
      have := hB i hi
      rw [gauss_two, gauss_two] at this
      have k : ((B i : ℤ) : ℝ) = _ := congrArg (fun n : ℤ => (n : ℝ)) this
      push_cast at k
      rw [k, bC]; ring)
    (fun i hi => by
      have := hC i hi
      rw [gauss_two, gauss_two] at this
      have k : ((C i : ℤ) : ℝ) = _ := congrArg (fun n : ℤ => (n : ℝ)) this
      push_cast at k
      rw [k, cC]
      cases i with
      | zero => simp
      | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring)
  obtain ⟨x, -⟩ := h.diam_eq
  exact core hd low hβ S x

/-- **Main theorem.** For all `d ≥ 3` and all natural `β ≤ 2^d - 2` no finite distance-regular graph has classical
parameters `(d,2,1,β)`. -/
theorem no_drg_classical_all_beta {V : Type*} [Finite V] (G : SimpleGraph V) {d β : ℕ} (hd : 3 ≤ d) (hβ : β ≤ 2 ^ d - 2) :
    ¬ HasClassicalParameters G d 2 1 β := by
  have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  refine no_drg_classical_int G hd ?_
  have : (β : ℤ) + 2 ≤ (2 ^ d : ℕ) := by exact_mod_cast (by omega : β + 2 ≤ 2 ^ d)
  push_cast at this; omega

/-- The form used in the classification: `β ≥ 2^d - 1` for every graph with these parameters. -/
theorem beta_ge {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ} {β : ℤ} (hd : 3 ≤ d) (H : HasClassicalParameters G d 2 1 β) :
    2 ^ d - 1 ≤ β := by
  by_contra k
  exact no_drg_classical_int G hd (by omega) H

/-- `d = 3`, `β = 5`: the intersection array `{35,24,8;1,6,28}`. -/
theorem no_drg_35_24_8 {V : Type*} [Finite V] (G : SimpleGraph V) :
    ¬ IsDRG G 3 (fun i => [35, 24, 8].getD i 0) (fun i => [0, 1, 6, 28].getD i 0) := fun h =>
  no_drg_classical_int G (β := 5) le_rfl (by norm_num) ⟨_, _, h, by decide, by decide⟩

/-- `d = 4`, `β = 11`: the intersection array `{165,140,96,32;1,6,28,120}`. -/
theorem no_drg_165_140_96_32 {V : Type*} [Finite V] (G : SimpleGraph V) :
    ¬ IsDRG G 4 (fun i => [165, 140, 96, 32].getD i 0) (fun i => [0, 1, 6, 28, 120].getD i 0) := fun h =>
  no_drg_classical_int G (β := 11) (by norm_num) (by norm_num) ⟨_, _, h, by decide, by decide⟩

end DRGClassicalAllBeta
end partM

section partN
open Finset

namespace DRGClassicalAllBeta

/-- Rank of a `3 × 3` matrix over `F₂`, coded by nine bits (rows `n % 8`, `n / 8 % 8`, `n / 64`). -/
def rk (n : ℕ) : ℕ :=
  (if n % 8 = 0 then 0 else 1) + (if n / 8 % 8 = 0 ∨ n / 8 % 8 = n % 8 then 0 else 1)
    + if n / 64 = 0 ∨ n / 64 = n % 8 ∨ n / 64 = n / 8 % 8 ∨ n / 64 = Nat.xor (n % 8) (n / 8 % 8) then 0 else 1

/-- The 49 matrices of rank one. -/
def R1 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 18, 24, 27, 32, 36, 40, 45, 48, 54, 56, 63, 64, 65, 72, 73, 128, 130, 144, 146, 192, 195, 216, 219, 256, 260, 288, 292, 320, 325, 360, 365, 384, 390, 432, 438, 448, 455, 504, 511]

/-- One pass over all 512 matrices `w`: rank zero only at `0`, a rank-one step down exists, steps change the rank by at most
one, and the numbers of steps up and down are those of `{49,36,16;1,6,28}`. -/
def okRank (w : ℕ) : Bool :=
  (rk w != 0 || w == 0) && (rk w == 0 || R1.any fun s => rk (Nat.xor w s) + 1 == rk w) && (R1.all fun s => rk (Nat.xor w s) ≤ rk w + 1)
    && (R1.filter fun s => rk (Nat.xor w s) = rk w + 1).length == [49, 36, 16].getD (rk w) 0
    && (R1.filter fun s => rk (Nat.xor w s) + 1 = rk w).length == [0, 1, 6, 28].getD (rk w) 0
    && rk w ≤ 3

theorem okRank_all : ((List.range 512).all okRank) = true := by decide +kernel

theorem R1_eq : (List.range 512).filter (fun s => rk s = 1) = R1 := by decide +kernel

theorem ok {w : ℕ} (hw : w < 512) : okRank w = true := List.all_eq_true.1 okRank_all w (List.mem_range.2 hw)

theorem mem_R1 {s : ℕ} : s ∈ R1 ↔ s < 512 ∧ rk s = 1 := by
  rw [← R1_eq]; simp

theorem xlt {a b : ℕ} (ha : a < 512) (hb : b < 512) : Nat.xor a b < 512 := Nat.xor_lt_two_pow (n := 9) ha hb

theorem xor_can (a b : ℕ) : Nat.xor a (Nat.xor a b) = b := by
  change a ^^^ (a ^^^ b) = b; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- The bilinear forms graph `Bil₂(3 × 3)`: matrices over `F₂`, joined when the difference has rank one. -/
def Bil33 : SimpleGraph (Fin 512) where
  Adj m n := rk (Nat.xor m n) = 1
  symm := ⟨fun m n h => by rw [show Nat.xor (n : ℕ) m = Nat.xor m n from Nat.xor_comm _ _]; exact h⟩
  loopless := ⟨fun m h => by rw [show Nat.xor (m : ℕ) m = 0 from Nat.xor_self _] at h; exact absurd h (by decide)⟩

theorem walk_ge {m n : Fin 512} (p : Bil33.Walk m n) : rk (Nat.xor m n) ≤ p.length := by
  induction p with
  | nil => rename_i u; rw [show Nat.xor (u : ℕ) u = 0 from Nat.xor_self _, show rk 0 = 0 by decide]; exact Nat.zero_le _
  | cons h p ih =>
    rename_i u v w
    have k := ok (xlt v.2 w.2)
    simp only [okRank, Bool.and_eq_true] at k
    have a := List.all_eq_true.1 k.1.1.1.2 (Nat.xor u v) (mem_R1.2 ⟨xlt u.2 v.2, h⟩)
    have e : Nat.xor (Nat.xor v w) (Nat.xor u v) = Nat.xor u w := by
      change ((v : ℕ) ^^^ w) ^^^ (u ^^^ v) = u ^^^ w
      rw [Nat.xor_comm (u : ℕ) v, Nat.xor_comm (v : ℕ) w, Nat.xor_assoc, ← Nat.xor_assoc (v : ℕ) v, Nat.xor_self, Nat.zero_xor, Nat.xor_comm]
    rw [e] at a
    have := of_decide_eq_true a
    rw [SimpleGraph.Walk.length_cons]; omega

theorem walk_le : ∀ (r : ℕ) (m n : Fin 512), rk (Nat.xor m n) = r → ∃ p : Bil33.Walk m n, p.length = r := by
  intro r
  induction r with
  | zero =>
    intro m n h
    have k := ok (xlt m.2 n.2)
    simp only [okRank, Bool.and_eq_true] at k
    have a := k.1.1.1.1.1
    rw [h] at a
    have z : Nat.xor (m : ℕ) n = 0 := by simpa using a
    have : m = n := Fin.ext (by have := xor_can (m : ℕ) n; rw [z] at this; rw [← this]; exact (Nat.xor_zero _).symm)
    subst this; exact ⟨.nil, rfl⟩
  | succ r ih =>
    intro m n h
    have k := ok (xlt m.2 n.2)
    simp only [okRank, Bool.and_eq_true] at k
    have a := k.1.1.1.1.2
    rw [h, Bool.or_eq_true] at a
    obtain ⟨s, hs, e⟩ := List.any_eq_true.1 (a.resolve_left (by simp))
    have e' : rk (Nat.xor (Nat.xor m n) s) = r := by simpa using e
    obtain ⟨sl, s1⟩ := mem_R1.1 hs
    let v : Fin 512 := ⟨Nat.xor m s, xlt m.2 sl⟩
    have av : Bil33.Adj m v := by show rk (Nat.xor m (Nat.xor m s)) = 1; rw [xor_can]; exact s1
    obtain ⟨p, hp⟩ := ih v n (by
      rw [← e']; congr 1
      change ((m : ℕ) ^^^ s) ^^^ n = (m ^^^ n) ^^^ s
      rw [Nat.xor_assoc, Nat.xor_comm s, ← Nat.xor_assoc])
    exact ⟨.cons av p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

theorem Bil33_dist (m n : Fin 512) : Bil33.dist m n = rk (Nat.xor m n) := by
  obtain ⟨p, hp⟩ := walk_le _ m n rfl
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := Bil33) (u := m) (v := n) ⟨p⟩
  rw [← hq]; exact walk_ge q

theorem count (x y : Fin 512) (P : ℕ → Prop) [DecidablePred P] :
    {z | Bil33.Adj y z ∧ P (Bil33.dist x z)}.ncard = (R1.filter fun s => P (rk (Nat.xor (Nat.xor x y) s))).length := by
  have nd : R1.Nodup := by rw [← R1_eq]; exact List.Nodup.filter _ List.nodup_range
  let F : ℕ → Fin 512 := fun s => ⟨Nat.xor y s % 512, Nat.mod_lt _ (by norm_num)⟩
  have Fv : ∀ s, s < 512 → (F s : ℕ) = Nat.xor y s := fun s hs => Nat.mod_eq_of_lt (xlt y.2 hs)
  have as : ∀ s, Nat.xor (Nat.xor (x : ℕ) y) s = Nat.xor x (Nat.xor y s) := fun s => Nat.xor_assoc _ _ _
  have key : {z | Bil33.Adj y z ∧ P (Bil33.dist x z)}
      = F '' ((R1.filter fun s => P (rk (Nat.xor (Nat.xor x y) s))).toFinset : Set ℕ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, List.coe_toFinset, List.mem_filter, decide_eq_true_eq, Bil33_dist]
    constructor
    · rintro ⟨a, b⟩
      have l := xlt y.2 z.2
      exact ⟨Nat.xor y z, ⟨mem_R1.2 ⟨l, a⟩, by rw [as, xor_can]; exact b⟩, Fin.ext (by rw [Fv _ l, xor_can])⟩
    · rintro ⟨s, ⟨hs, b⟩, rfl⟩
      obtain ⟨sl, s1⟩ := mem_R1.1 hs
      refine ⟨?_, ?_⟩
      · show rk (Nat.xor y (F s)) = 1
        rw [Fv s sl, xor_can]; exact s1
      · rw [Fv s sl, ← as]; exact b
  have inj : Set.InjOn F ((R1.filter fun s => P (rk (Nat.xor (Nat.xor x y) s))).toFinset : Set ℕ) := by
    intro s hs t ht e
    rw [List.coe_toFinset] at hs ht
    have ls := (mem_R1.1 (List.mem_filter.1 hs).1).1
    have lt := (mem_R1.1 (List.mem_filter.1 ht).1).1
    have := congrArg Fin.val e
    rw [Fv s ls, Fv t lt] at this
    rw [← xor_can y s, this, xor_can]
  rw [key, Set.InjOn.ncard_image inj, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nd.filter _)]

/-- **Sharpness.** The bilinear forms graph `Bil₂(3 × 3)` has classical parameters `(3,2,1,2^3-1)`: the definition is satisfied
at `d = 3`, and the bound `β ≤ 2^d - 2` cannot be raised. -/
theorem control_bil33 : HasClassicalParameters Bil33 3 2 1 (2 ^ 3 - 1) := by
  refine ⟨fun i => [49, 36, 16].getD i 0, fun i => [0, 1, 6, 28].getD i 0,
    ⟨⟨fun m n => ?_⟩, fun x y => ?_, ⟨0, ⟨273, by norm_num⟩, ?_⟩, fun x y => ?_, fun x y => ?_⟩, by decide, by decide⟩
  · obtain ⟨p, -⟩ := walk_le _ m n rfl; exact ⟨p⟩
  · have k := ok (xlt x.2 y.2)
    simp only [okRank, Bool.and_eq_true] at k
    rw [Bil33_dist]; exact of_decide_eq_true k.2
  · rw [Bil33_dist]; decide
  · have k := ok (xlt x.2 y.2)
    simp only [okRank, Bool.and_eq_true] at k
    rw [count x y (fun t => t = Bil33.dist x y + 1), Bil33_dist]
    exact beq_iff_eq.1 k.1.1.2
  · have k := ok (xlt x.2 y.2)
    simp only [okRank, Bool.and_eq_true] at k
    rw [count x y (fun t => t + 1 = Bil33.dist x y), Bil33_dist]
    exact beq_iff_eq.1 k.1.2

end DRGClassicalAllBeta
end partN

#print axioms DRGClassicalAllBeta.no_drg_classical_all_beta
#print axioms DRGClassicalAllBeta.no_drg_classical_int
#print axioms DRGClassicalAllBeta.beta_ge
#print axioms DRGClassicalAllBeta.no_drg_35_24_8
#print axioms DRGClassicalAllBeta.no_drg_165_140_96_32
#print axioms DRGClassicalAllBeta.control_d2
#print axioms DRGClassicalAllBeta.control_bil33
#print axioms DRGClassicalAllBeta.closed
#print axioms DRGClassicalAllBeta.integral
#print axioms DRGClassicalAllBeta.sos
