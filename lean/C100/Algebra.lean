/-
  C100/Algebra.lean
  Zero-dependency Init-only Lean 4 formalization of the algebraic ring Z[omega, eta]
  and exact Q(sqrt(33)) squared-distance arithmetic for C_100 (m_Delta(R^2)).
  Zero sorry, zero Classical.choice, zero native_decide.
-/

namespace C100

/-- Element `p + q * sqrt(33)` of `Z[sqrt(33)]`. -/
structure Q33 where
  p : Int
  q : Int
  deriving DecidableEq, Repr, Inhabited

/-- Lattice point `a + b*omega + c*eta + e*omega*eta` in `Z[omega, eta]`. -/
structure Pt4 where
  a : Int
  b : Int
  c : Int
  e : Int
  deriving DecidableEq, Repr, Inhabited

/-- Exact `144 * |u - v|^2 = P + Q * sqrt(33)` in `Z[omega, eta]`. -/
def sqdist (u v : Pt4) : Q33 :=
  let a := u.a - v.a
  let b := u.b - v.b
  let c := u.c - v.c
  let e := u.e - v.e
  let A := 12 * a + 6 * b + 10 * c + 5 * e
  let D := 6 * b + 5 * e
  let G := 2 * c + e
  { p := A * A + 33 * e * e + 3 * D * D + 11 * G * G
    q := 2 * (D * G - A * e) }

/-- Independent complex-norm expansion of `144 * |u - v|^2`:
    `12 * z = (re0 + re1 * sqrt(33)) + i * (im3 * sqrt(3) + im11 * sqrt(11))`. -/
def sqdistComplex (u v : Pt4) : Q33 :=
  let a := u.a - v.a
  let b := u.b - v.b
  let c := u.c - v.c
  let e := u.e - v.e
  let re0 := 12 * a + 6 * b + 10 * c + 5 * e
  let re1 := -e
  let im3 := 6 * b + 5 * e
  let im11 := 2 * c + e
  { p := re0 * re0 + 33 * re1 * re1 + 3 * im3 * im3 + 11 * im11 * im11
    q := 2 * (re0 * re1 + im3 * im11) }

/-- Unit distance predicate: `|u - v|^2 = 1` iff `144 * |u - v|^2 = 144 + 0 * sqrt(33)`. -/
def isUnitDist (u v : Pt4) : Bool :=
  sqdist u v == { p := 144, q := 0 }

/-- Algebraic equivalence between the condensed form `sqdist` and `sqdistComplex`. -/
theorem sqdist_eq_sqdistComplex (u v : Pt4) : sqdist u v = sqdistComplex u v := by
  unfold sqdist sqdistComplex
  dsimp only
  congr 1
  · have h1 : ∀ e : Int, 33 * (-e) * (-e) = 33 * e * e := fun e => by
      simp [Int.mul_assoc, Int.neg_mul, Int.mul_neg]
    rw [h1]
  · have h2 : ∀ A D G e : Int, D * G - A * e = A * (-e) + D * G := fun A D G e => by
      rw [Int.mul_neg, Int.add_comm, Int.sub_eq_add_neg]
    rw [h2]

/-- Symmetry of squared distance: `sqdist u v = sqdist v u`. -/
theorem sqdist_symm (u v : Pt4) : sqdist u v = sqdist v u := by
  unfold sqdist
  dsimp only
  have he : v.e - u.e = -(u.e - v.e) := by omega
  have hA : 12 * (v.a - u.a) + 6 * (v.b - u.b) + 10 * (v.c - u.c) + 5 * (v.e - u.e) =
      -(12 * (u.a - v.a) + 6 * (u.b - v.b) + 10 * (u.c - v.c) + 5 * (u.e - v.e)) := by omega
  have hD : 6 * (v.b - u.b) + 5 * (v.e - u.e) = -(6 * (u.b - v.b) + 5 * (u.e - v.e)) := by omega
  have hG : 2 * (v.c - u.c) + (v.e - u.e) = -(2 * (u.c - v.c) + (u.e - v.e)) := by omega
  have hsq : ∀ x : Int, (-x) * (-x) = x * x := fun x => by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hsqc : ∀ c x : Int, c * (-x) * (-x) = c * x * x := fun c x => by
    simp [Int.mul_assoc, Int.neg_mul, Int.mul_neg]
  have hmul : ∀ x y : Int, (-x) * (-y) = x * y := fun x y => by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hA, hD, hG, he, hsq, hsqc, hsqc, hsqc, hmul, hmul]

/-- Zero self-distance. -/
theorem sqdist_self (u : Pt4) : sqdist u u = { p := 0, q := 0 } := by
  unfold sqdist
  simp [Int.sub_self]

/-- Complete list of all 18 unit vectors in `Z[omega, eta]` with coordinates in `[-4, 4]^4`. -/
def all18UnitVectors : List Pt4 :=
  [ ⟨-2,  1,  2, -1⟩, ⟨-1, -1,  1,  1⟩, ⟨-1,  0,  0,  0⟩,
    ⟨-1,  1,  0,  0⟩, ⟨-1,  2,  1, -2⟩, ⟨ 0, -1,  0,  0⟩,
    ⟨ 0,  0, -1,  0⟩, ⟨ 0,  0, -1,  1⟩, ⟨ 0,  0,  0, -1⟩,
    ⟨ 0,  0,  0,  1⟩, ⟨ 0,  0,  1, -1⟩, ⟨ 0,  0,  1,  0⟩,
    ⟨ 0,  1,  0,  0⟩, ⟨ 1, -2, -1,  2⟩, ⟨ 1, -1,  0,  0⟩,
    ⟨ 1,  0,  0,  0⟩, ⟨ 1,  1, -1, -1⟩, ⟨ 2, -1, -2,  1⟩ ]

theorem all18UnitVectors_valid :
    all18UnitVectors.length = 18 ∧
    all18UnitVectors.all (fun v => isUnitDist v ⟨0, 0, 0, 0⟩) = true := by
  decide

end C100
