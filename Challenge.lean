module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Integer-Index Finite-Depth Irreducible Subfactors Need Not Be Kac-Coideal

We answer MathOverflow question 179838 (Sebastien Palcoux) in the negative via the index-4,
depth-3 `S₃` Bisch-Haagerup (`D₅^{(1)}`) subfactor, and establish odd/even FPdim quantization,
Takeuchi Kac-algebra coideal realization, the 6-way Bisch-Haagerup Kac-coideal theorem, the
dihedral parity dichotomy, the squarefree-index classification, and `A₅` overgroup necessity.
-/

@[expose] public section

namespace Mathoverflow179838

structure RigidCStar2Cat where
  Obj : Type
  Hom1 : Obj → Obj → Type 1
  Hom2 : {a b : Obj} → Hom1 a b → Hom1 a b → Type
  [instAddCommGroup : ∀ {a b : Obj} (X Y : Hom1 a b), AddCommGroup (Hom2 X Y)]
  [instModule : ∀ {a b : Obj} (X Y : Hom1 a b), Module ℂ (Hom2 X Y)]
  [instFiniteDimensional : ∀ {a b : Obj} (X Y : Hom1 a b), FiniteDimensional ℂ (Hom2 X Y)]
  id2 : {a b : Obj} → (X : Hom1 a b) → Hom2 X X
  vcomp : {a b : Obj} → {X Y Z : Hom1 a b} → Hom2 X Y → Hom2 Y Z → Hom2 X Z
  vcomp_assoc : ∀ {a b : Obj} {W X Y Z : Hom1 a b} (f : Hom2 W X) (g : Hom2 X Y) (h : Hom2 Y Z),
    vcomp (vcomp f g) h = vcomp f (vcomp g h)
  id2_vcomp : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), vcomp (id2 X) f = f
  vcomp_id2 : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), vcomp f (id2 Y) = f
  add_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f₁ f₂ : Hom2 X Y) (g : Hom2 Y Z),
    vcomp (f₁ + f₂) g = vcomp f₁ g + vcomp f₂ g
  vcomp_add : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f : Hom2 X Y) (g₁ g₂ : Hom2 Y Z),
    vcomp f (g₁ + g₂) = vcomp f g₁ + vcomp f g₂
  smul_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (c : ℂ) (f : Hom2 X Y) (g : Hom2 Y Z),
    vcomp (c • f) g = c • vcomp f g
  vcomp_smul : ∀ {a b : Obj} {X Y Z : Hom1 a b} (c : ℂ) (f : Hom2 X Y) (g : Hom2 Y Z),
    vcomp f (c • g) = c • vcomp f g
  dag : {a b : Obj} → {X Y : Hom1 a b} → Hom2 X Y → Hom2 Y X
  dag_dag : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), dag (dag f) = f
  dag_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f : Hom2 X Y) (g : Hom2 Y Z),
    dag (vcomp f g) = vcomp (dag g) (dag f)
  dag_id2 : ∀ {a b : Obj} (X : Hom1 a b), dag (id2 X) = id2 X
  dag_add : ∀ {a b : Obj} {X Y : Hom1 a b} (f g : Hom2 X Y), dag (f + g) = dag f + dag g
  dag_smul : ∀ {a b : Obj} {X Y : Hom1 a b} (c : ℂ) (f : Hom2 X Y), dag (c • f) = star c • dag f
  vcomp_dag_eq_zero : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), vcomp f (dag f) = 0 → f = 0
  vcomp_dag_scalar_nonneg : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y) (c : ℂ),
    vcomp f (dag f) = c • id2 X → id2 X ≠ 0 → 0 ≤ c.re
  zero1 : (a b : Obj) → Hom1 a b
  id2_zero1 : ∀ (a b : Obj), id2 (zero1 a b) = 0
  dsum : {a b : Obj} → Hom1 a b → Hom1 a b → Hom1 a b
  inl : {a b : Obj} → (X Y : Hom1 a b) → Hom2 X (dsum X Y)
  inr : {a b : Obj} → (X Y : Hom1 a b) → Hom2 Y (dsum X Y)
  inl_dag : ∀ {a b : Obj} (X Y : Hom1 a b), vcomp (inl X Y) (dag (inl X Y)) = id2 X
  inr_dag : ∀ {a b : Obj} (X Y : Hom1 a b), vcomp (inr X Y) (dag (inr X Y)) = id2 Y
  inl_dag_inr : ∀ {a b : Obj} (X Y : Hom1 a b), vcomp (inl X Y) (dag (inr X Y)) = 0
  dag_inl_add_dag_inr : ∀ {a b : Obj} (X Y : Hom1 a b),
    vcomp (dag (inl X Y)) (inl X Y) + vcomp (dag (inr X Y)) (inr X Y) = id2 (dsum X Y)
  splitProj : ∀ {a b : Obj} {X : Hom1 a b} (p : Hom2 X X), vcomp p p = p → dag p = p →
    ∃ (Y : Hom1 a b) (ι : Hom2 Y X), vcomp ι (dag ι) = id2 Y ∧ vcomp (dag ι) ι = p
  one1 : (a : Obj) → Hom1 a a
  finrank_one1 : ∀ (a : Obj), Module.finrank ℂ (Hom2 (one1 a) (one1 a)) = 1
  comp1 : {a b c : Obj} → Hom1 a b → Hom1 b c → Hom1 a c
  hcomp : {a b c : Obj} → {X₁ X₂ : Hom1 a b} → {Y₁ Y₂ : Hom1 b c} →
    Hom2 X₁ X₂ → Hom2 Y₁ Y₂ → Hom2 (comp1 X₁ Y₁) (comp1 X₂ Y₂)
  hcomp_id2 : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    hcomp (id2 X) (id2 Y) = id2 (comp1 X Y)
  hcomp_vcomp : ∀ {a b c : Obj} {X₁ X₂ X₃ : Hom1 a b} {Y₁ Y₂ Y₃ : Hom1 b c}
    (f₁ : Hom2 X₁ X₂) (f₂ : Hom2 X₂ X₃) (g₁ : Hom2 Y₁ Y₂) (g₂ : Hom2 Y₂ Y₃),
    vcomp (hcomp f₁ g₁) (hcomp f₂ g₂) = hcomp (vcomp f₁ f₂) (vcomp g₁ g₂)
  dag_hcomp : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    dag (hcomp f g) = hcomp (dag f) (dag g)
  add_hcomp : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (f₁ f₂ : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    hcomp (f₁ + f₂) g = hcomp f₁ g + hcomp f₂ g
  hcomp_add : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (f : Hom2 X₁ X₂) (g₁ g₂ : Hom2 Y₁ Y₂),
    hcomp f (g₁ + g₂) = hcomp f g₁ + hcomp f g₂
  smul_hcomp : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (z : ℂ) (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    hcomp (z • f) g = z • hcomp f g
  hcomp_smul : ∀ {a b c : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c}
    (z : ℂ) (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂),
    hcomp f (z • g) = z • hcomp f g
  assoc : {a b c d : Obj} → (X : Hom1 a b) → (Y : Hom1 b c) → (Z : Hom1 c d) →
    Hom2 (comp1 (comp1 X Y) Z) (comp1 X (comp1 Y Z))
  assoc_dag : ∀ {a b c d : Obj} (X : Hom1 a b) (Y : Hom1 b c) (Z : Hom1 c d),
    vcomp (assoc X Y Z) (dag (assoc X Y Z)) = id2 (comp1 (comp1 X Y) Z)
  dag_assoc : ∀ {a b c d : Obj} (X : Hom1 a b) (Y : Hom1 b c) (Z : Hom1 c d),
    vcomp (dag (assoc X Y Z)) (assoc X Y Z) = id2 (comp1 X (comp1 Y Z))
  assoc_natural : ∀ {a b c d : Obj} {X₁ X₂ : Hom1 a b} {Y₁ Y₂ : Hom1 b c} {Z₁ Z₂ : Hom1 c d}
    (f : Hom2 X₁ X₂) (g : Hom2 Y₁ Y₂) (h : Hom2 Z₁ Z₂),
    vcomp (hcomp (hcomp f g) h) (assoc X₂ Y₂ Z₂) = vcomp (assoc X₁ Y₁ Z₁) (hcomp f (hcomp g h))
  leftUnitor : {a b : Obj} → (X : Hom1 a b) → Hom2 (comp1 (one1 a) X) X
  leftUnitor_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (leftUnitor X) (dag (leftUnitor X)) = id2 (comp1 (one1 a) X)
  dag_leftUnitor : ∀ {a b : Obj} (X : Hom1 a b), vcomp (dag (leftUnitor X)) (leftUnitor X) = id2 X
  leftUnitor_natural : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y),
    vcomp (hcomp (id2 (one1 a)) f) (leftUnitor Y) = vcomp (leftUnitor X) f
  rightUnitor : {a b : Obj} → (X : Hom1 a b) → Hom2 (comp1 X (one1 b)) X
  rightUnitor_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (rightUnitor X) (dag (rightUnitor X)) = id2 (comp1 X (one1 b))
  dag_rightUnitor : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (dag (rightUnitor X)) (rightUnitor X) = id2 X
  rightUnitor_natural : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y),
    vcomp (hcomp f (id2 (one1 b))) (rightUnitor Y) = vcomp (rightUnitor X) f
  pentagon : ∀ {a b c d e : Obj} (W : Hom1 a b) (X : Hom1 b c) (Y : Hom1 c d) (Z : Hom1 d e),
    vcomp (vcomp (hcomp (assoc W X Y) (id2 Z)) (assoc W (comp1 X Y) Z))
      (hcomp (id2 W) (assoc X Y Z)) =
      vcomp (assoc (comp1 W X) Y Z) (assoc W X (comp1 Y Z))
  triangle : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    vcomp (assoc X (one1 b) Y) (hcomp (id2 X) (leftUnitor Y)) = hcomp (rightUnitor X) (id2 Y)
  conj1 : {a b : Obj} → Hom1 a b → Hom1 b a
  qdim : {a b : Obj} → Hom1 a b → ℝ
  coevR : {a b : Obj} → (X : Hom1 a b) → Hom2 (one1 a) (comp1 X (conj1 X))
  coevL : {a b : Obj} → (X : Hom1 a b) → Hom2 (one1 b) (comp1 (conj1 X) X)
  zigzag_right : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (vcomp (vcomp (dag (leftUnitor X)) (hcomp (coevR X) (id2 X))) (assoc X (conj1 X) X))
      (vcomp (hcomp (id2 X) (dag (coevL X))) (rightUnitor X)) = id2 X
  zigzag_left : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (vcomp (vcomp (dag (leftUnitor (conj1 X))) (hcomp (coevL X) (id2 (conj1 X))))
      (assoc (conj1 X) X (conj1 X)))
      (vcomp (hcomp (id2 (conj1 X)) (dag (coevR X))) (rightUnitor (conj1 X))) = id2 (conj1 X)
  coevR_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (coevR X) (dag (coevR X)) = (qdim X : ℂ) • id2 (one1 a)
  coevL_dag : ∀ {a b : Obj} (X : Hom1 a b),
    vcomp (coevL X) (dag (coevL X)) = (qdim X : ℂ) • id2 (one1 b)
  qtrace_comm : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y) (g : Hom2 Y X),
    vcomp (vcomp (coevR X) (hcomp (vcomp f g) (id2 (conj1 X)))) (dag (coevR X)) =
      vcomp (vcomp (coevR Y) (hcomp (vcomp g f) (id2 (conj1 Y)))) (dag (coevR Y))
  qdim_comp1 : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c), qdim (comp1 X Y) = qdim X * qdim Y
  qdim_conj1 : ∀ {a b : Obj} (X : Hom1 a b), qdim (conj1 X) = qdim X
  conjComp : {a b c : Obj} → (X : Hom1 a b) → (Y : Hom1 b c) →
    Hom2 (comp1 (conj1 Y) (conj1 X)) (conj1 (comp1 X Y))
  conjComp_dag : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    vcomp (conjComp X Y) (dag (conjComp X Y)) = id2 (comp1 (conj1 Y) (conj1 X))
  dag_conjComp : ∀ {a b c : Obj} (X : Hom1 a b) (Y : Hom1 b c),
    vcomp (dag (conjComp X Y)) (conjComp X Y) = id2 (conj1 (comp1 X Y))
  conjMap : {a b : Obj} → {X Y : Hom1 a b} → Hom2 X Y → Hom2 (conj1 X) (conj1 Y)
  conjMap_id2 : ∀ {a b : Obj} (X : Hom1 a b), conjMap (id2 X) = id2 (conj1 X)
  conjMap_vcomp : ∀ {a b : Obj} {X Y Z : Hom1 a b} (f : Hom2 X Y) (g : Hom2 Y Z),
    conjMap (vcomp f g) = vcomp (conjMap f) (conjMap g)
  conjMap_dag : ∀ {a b : Obj} {X Y : Hom1 a b} (f : Hom2 X Y), conjMap (dag f) = dag (conjMap f)

instance RigidCStar2Cat.hom2AddCommGroup (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) : AddCommGroup (C.Hom2 X Y) :=
  C.instAddCommGroup X Y

instance RigidCStar2Cat.hom2Module (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) : Module ℂ (C.Hom2 X Y) :=
  C.instModule X Y

instance RigidCStar2Cat.hom2FiniteDimensional (C : RigidCStar2Cat) {a b : C.Obj}
    (X Y : C.Hom1 a b) : FiniteDimensional ℂ (C.Hom2 X Y) :=
  C.instFiniteDimensional X Y

structure RigidCStar2Cat.UnitaryIso2 (C : RigidCStar2Cat) {a b : C.Obj} (X Y : C.Hom1 a b) where
  hom : C.Hom2 X Y
  hom_dag : C.vcomp hom (C.dag hom) = C.id2 X
  dag_hom : C.vcomp (C.dag hom) hom = C.id2 Y

def RigidCStar2Cat.UnitarilyIso (C : RigidCStar2Cat) {a b : C.Obj} (X Y : C.Hom1 a b) : Prop :=
  Nonempty (C.UnitaryIso2 X Y)

def RigidCStar2Cat.IsNonzero1 (C : RigidCStar2Cat) {a b : C.Obj} (X : C.Hom1 a b) : Prop :=
  C.id2 X ≠ 0

def RigidCStar2Cat.IsSimple1 (C : RigidCStar2Cat) {a b : C.Obj} (X : C.Hom1 a b) : Prop :=
  Module.finrank ℂ (C.Hom2 X X) = 1

def RigidCStar2Cat.IsSubobject (C : RigidCStar2Cat) {a b : C.Obj} (Y Z : C.Hom1 a b) : Prop :=
  ∃ ι : C.Hom2 Y Z, C.vcomp ι (C.dag ι) = C.id2 Y

def RigidCStar2Cat.IsOrthogonalProj (C : RigidCStar2Cat) {a b : C.Obj}
    {X : C.Hom1 a b} (e : C.Hom2 X X) : Prop :=
  C.vcomp e e = e ∧ C.dag e = e

structure SubfactorInclusion (C : RigidCStar2Cat) where
  N : C.Obj
  M : C.Obj
  gen : C.Hom1 N M
  gen_nonzero : C.IsNonzero1 gen

def SubfactorInclusion.index {C : RigidCStar2Cat} (S : SubfactorInclusion C) : ℝ :=
  C.qdim S.gen ^ 2

def SubfactorInclusion.altEven {C : RigidCStar2Cat} (S : SubfactorInclusion C) : ℕ → C.Hom1 S.N S.N
  | 0 => C.one1 S.N
  | k + 1 => C.comp1 (S.altEven k) (C.comp1 S.gen (C.conj1 S.gen))

def SubfactorInclusion.altOdd {C : RigidCStar2Cat} (S : SubfactorInclusion C) (k : ℕ) :
    C.Hom1 S.N S.M :=
  C.comp1 (S.altEven k) S.gen

def SubfactorInclusion.HasOddMarkovTrace {C : RigidCStar2Cat} (S : SubfactorInclusion C)
    (k : ℕ) (e : C.Hom2 (S.altOdd k) (S.altOdd k)) (z : ℂ) : Prop :=
  C.vcomp (C.vcomp (C.coevR (S.altOdd k)) (C.hcomp e (C.id2 (C.conj1 (S.altOdd k)))))
    (C.dag (C.coevR (S.altOdd k))) =
    ((C.qdim S.gen ^ (2 * k + 1) : ℝ) : ℂ) • (z • C.id2 (C.one1 S.N))

def SubfactorInclusion.IsIrreducible {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  C.IsSimple1 S.gen

def SubfactorInclusion.HasDepthAtMost {C : RigidCStar2Cat} (S : SubfactorInclusion C)
    (d : ℕ) : Prop :=
  (∀ (k : ℕ) (Z : C.Hom1 S.N S.N), C.IsSimple1 Z → C.IsSubobject Z (S.altEven k) →
    ∃ j : ℕ, 2 * j ≤ d ∧ C.IsSubobject Z (S.altEven j)) ∧
  (∀ (k : ℕ) (Y : C.Hom1 S.N S.M), C.IsSimple1 Y → C.IsSubobject Y (S.altOdd k) →
    ∃ j : ℕ, 2 * j + 1 ≤ d ∧ C.IsSubobject Y (S.altOdd j))

def SubfactorInclusion.IsFiniteDepth {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∃ d : ℕ, S.HasDepthAtMost d

def SubfactorInclusion.HasIntegerIndex {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ S.index = (n : ℝ)

def SubfactorInclusion.IsDepthAtMostTwo {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∀ Y : C.Hom1 S.N S.M, C.IsSimple1 Y → C.IsSubobject Y (S.altOdd 1) → C.IsSubobject Y (S.altOdd 0)

structure Unitary2Functor (C D : RigidCStar2Cat) where
  mapObj : C.Obj → D.Obj
  map1 : {a b : C.Obj} → C.Hom1 a b → D.Hom1 (mapObj a) (mapObj b)
  map2 : {a b : C.Obj} → {X Y : C.Hom1 a b} → C.Hom2 X Y → D.Hom2 (map1 X) (map1 Y)
  map2_id2 : ∀ {a b : C.Obj} (X : C.Hom1 a b), map2 (C.id2 X) = D.id2 (map1 X)
  map2_vcomp : ∀ {a b : C.Obj} {X Y Z : C.Hom1 a b} (f : C.Hom2 X Y) (g : C.Hom2 Y Z),
    map2 (C.vcomp f g) = D.vcomp (map2 f) (map2 g)
  map2_dag : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (f : C.Hom2 X Y), map2 (C.dag f) = D.dag (map2 f)
  map2_add : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (f g : C.Hom2 X Y), map2 (f + g) = map2 f + map2 g
  map2_smul : ∀ {a b : C.Obj} {X Y : C.Hom1 a b} (z : ℂ) (f : C.Hom2 X Y),
    map2 (z • f) = z • map2 f
  map2_bijective : ∀ {a b : C.Obj} (X Y : C.Hom1 a b), Function.Bijective (@map2 a b X Y)
  mapOne : ∀ (a : C.Obj), D.UnitaryIso2 (D.one1 (mapObj a)) (map1 (C.one1 a))
  mapComp : ∀ {a b c : C.Obj} (X : C.Hom1 a b) (Y : C.Hom1 b c),
    D.UnitaryIso2 (D.comp1 (map1 X) (map1 Y)) (map1 (C.comp1 X Y))
  mapConj : ∀ {a b : C.Obj} (X : C.Hom1 a b), D.UnitaryIso2 (D.conj1 (map1 X)) (map1 (C.conj1 X))
  map_qdim : ∀ {a b : C.Obj} (X : C.Hom1 a b), D.qdim (map1 X) = C.qdim X

def SubfactorInclusion.StandardInvariantEquiv {C₁ C₂ : RigidCStar2Cat}
    (S₁ : SubfactorInclusion C₁) (S₂ : SubfactorInclusion C₂) : Prop :=
  ∃ (C₀ : RigidCStar2Cat) (S₀ : SubfactorInclusion C₀)
    (F₁ : Unitary2Functor C₀ C₁) (F₂ : Unitary2Functor C₀ C₂)
    (hN₁ : F₁.mapObj S₀.N = S₁.N) (hM₁ : F₁.mapObj S₀.M = S₁.M)
    (hN₂ : F₂.mapObj S₀.N = S₂.N) (hM₂ : F₂.mapObj S₀.M = S₂.M),
    C₁.UnitarilyIso (hN₁ ▸ hM₁ ▸ F₁.map1 S₀.gen) S₁.gen ∧
    C₂.UnitarilyIso (hN₂ ▸ hM₂ ▸ F₂.map1 S₀.gen) S₂.gen

def SubfactorInclusion.IsIntermediateOfIrreducibleDepthTwo {C : RigidCStar2Cat}
    (S : SubfactorInclusion C) : Prop :=
  ∃ (T : SubfactorInclusion C) (U : C.Hom1 T.N S.N) (W : C.Hom1 S.M T.M),
    C.IsNonzero1 U ∧ C.IsNonzero1 W ∧
    C.UnitarilyIso (C.comp1 (C.comp1 U S.gen) W) T.gen ∧
    T.IsIrreducible ∧ T.IsDepthAtMostTwo

def SubfactorInclusion.IsKacCoideal {C : RigidCStar2Cat} (S : SubfactorInclusion C) : Prop :=
  ∃ (D : RigidCStar2Cat) (S' : SubfactorInclusion D),
    S.StandardInvariantEquiv S' ∧ S'.IsIntermediateOfIrreducibleDepthTwo

def starLinearDual {V : Type} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
    (φ : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] ℂ where
  toFun x := star (φ (star x))
  map_add' x y := (congrArg (fun z => star (φ z)) (star_add x y)).trans
      ((congrArg star (φ.map_add (star x) (star y))).trans (star_add _ _))
  map_smul' c x := (congrArg (fun z => star (φ z)) (star_smul c x)).trans
      ((congrArg star (φ.map_smul (star c) (star x))).trans
        ((mul_comm (star c) (φ (star x)) ▸ star_mul (φ (star x)) (star c)).trans
          (congrArg (· * star (φ (star x))) (star_star c))))

structure KacAlgebra where
  Carrier : Type
  [instRing : Ring Carrier]
  [instAlgebra : Algebra ℂ Carrier]
  [instStarRing : StarRing Carrier]
  [instStarModule : StarModule ℂ Carrier]
  [instFiniteDimensional : FiniteDimensional ℂ Carrier]
  comul : Carrier →ₗ[ℂ] TensorProduct ℂ Carrier Carrier
  counit : Carrier →ₗ[ℂ] ℂ
  antipode : Carrier →ₗ[ℂ] Carrier
  haar : Carrier →ₗ[ℂ] ℂ
  comul_assoc : ∀ a : Carrier, (TensorProduct.assoc ℂ Carrier Carrier Carrier)
      ((TensorProduct.map comul LinearMap.id) (comul a)) =
      (TensorProduct.map LinearMap.id comul) (comul a)
  counit_comul_left : ∀ a : Carrier,
    (TensorProduct.lid ℂ Carrier) ((TensorProduct.map counit LinearMap.id) (comul a)) = a
  counit_comul_right : ∀ a : Carrier,
    (TensorProduct.rid ℂ Carrier) ((TensorProduct.map LinearMap.id counit) (comul a)) = a
  comul_one : comul 1 = 1
  comul_mul : ∀ a b : Carrier, comul (a * b) = comul a * comul b
  comul_star : ∀ (φ ψ : Carrier →ₗ[ℂ] ℂ) (a : Carrier),
    (TensorProduct.lid ℂ ℂ) ((TensorProduct.map φ ψ) (comul (star a))) =
      star ((TensorProduct.lid ℂ ℂ)
        ((TensorProduct.map (starLinearDual φ) (starLinearDual ψ)) (comul a)))
  counit_one : counit 1 = 1
  counit_mul : ∀ a b : Carrier, counit (a * b) = counit a * counit b
  counit_star : ∀ a : Carrier, counit (star a) = star (counit a)
  antipode_left : ∀ a : Carrier,
    LinearMap.mul' ℂ Carrier ((TensorProduct.map antipode LinearMap.id) (comul a)) =
      counit a • (1 : Carrier)
  antipode_right : ∀ a : Carrier,
    LinearMap.mul' ℂ Carrier ((TensorProduct.map LinearMap.id antipode) (comul a)) =
      counit a • (1 : Carrier)
  antipode_antipode : ∀ a : Carrier, antipode (antipode a) = a
  antipode_star : ∀ a : Carrier, antipode (star a) = star (antipode a)
  haar_one : haar 1 = 1
  haar_mul_comm : ∀ a b : Carrier, haar (a * b) = haar (b * a)
  haar_star_self_im : ∀ a : Carrier, (haar (star a * a)).im = 0
  haar_star_self_nonneg : ∀ a : Carrier, 0 ≤ (haar (star a * a)).re
  haar_star_self_eq_zero : ∀ a : Carrier, (haar (star a * a)).re = 0 → a = 0
  haar_antipode : ∀ a : Carrier, haar (antipode a) = haar a
  haar_comul_left : ∀ a : Carrier,
    (TensorProduct.lid ℂ Carrier) ((TensorProduct.map haar LinearMap.id) (comul a)) =
      haar a • (1 : Carrier)
  haar_comul_right : ∀ a : Carrier,
    (TensorProduct.rid ℂ Carrier) ((TensorProduct.map LinearMap.id haar) (comul a)) =
      haar a • (1 : Carrier)

instance KacAlgebra.carrierRing (A : KacAlgebra) : Ring A.Carrier := A.instRing

instance KacAlgebra.carrierAlgebra (A : KacAlgebra) : Algebra ℂ A.Carrier := A.instAlgebra

instance KacAlgebra.carrierStarRing (A : KacAlgebra) : StarRing A.Carrier := A.instStarRing

instance KacAlgebra.carrierStarModule (A : KacAlgebra) : StarModule ℂ A.Carrier := A.instStarModule

instance KacAlgebra.carrierFiniteDimensional (A : KacAlgebra) : FiniteDimensional ℂ A.Carrier :=
  A.instFiniteDimensional

noncomputable def KacAlgebra.dim (A : KacAlgebra) : ℕ := Module.finrank ℂ A.Carrier

structure LeftCoidealStarSubalgebra (A : KacAlgebra) where
  toSubmodule : Submodule ℂ A.Carrier
  one_mem : (1 : A.Carrier) ∈ toSubmodule
  mul_mem : ∀ {x y : A.Carrier}, x ∈ toSubmodule → y ∈ toSubmodule → x * y ∈ toSubmodule
  star_mem : ∀ {x : A.Carrier}, x ∈ toSubmodule → star x ∈ toSubmodule
  left_coideal : ∀ {b : A.Carrier}, b ∈ toSubmodule → A.comul b ∈ LinearMap.range
      (TensorProduct.map (LinearMap.id : A.Carrier →ₗ[ℂ] A.Carrier) toSubmodule.subtype)

def LeftCoidealStarSubalgebra.IsContainedIn {A : KacAlgebra}
    (I J : LeftCoidealStarSubalgebra A) : Prop :=
  I.toSubmodule ≤ J.toSubmodule

noncomputable def LeftCoidealStarSubalgebra.dim {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) : ℕ :=
  Module.finrank ℂ B.toSubmodule

def LeftCoidealStarSubalgebra.IsSubbialgebra {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) : Prop :=
  ∀ {b : A.Carrier}, b ∈ B.toSubmodule →
    A.comul b ∈ LinearMap.range (TensorProduct.map B.toSubmodule.subtype B.toSubmodule.subtype)

def LeftCoidealStarSubalgebra.IsHopfStarSubalgebra {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) : Prop :=
  B.IsSubbialgebra ∧ ∀ {b : A.Carrier}, b ∈ B.toSubmodule → A.antipode b ∈ B.toSubmodule

def LeftCoidealStarSubalgebra.IsHaarProjection {A : KacAlgebra}
    (B : LeftCoidealStarSubalgebra A) (p : A.Carrier) : Prop :=
  p ∈ B.toSubmodule ∧ p * p = p ∧ star p = p ∧ A.counit p = 1 ∧
  ∀ b : A.Carrier, b ∈ B.toSubmodule → b * p = A.counit b • p ∧ p * b = A.counit b • p

def IsExactFactorization {G : Type} [Group G] (F₁ F₂ : Subgroup G) : Prop :=
  F₁ ⊓ F₂ = ⊥ ∧ ∀ g : G, ∃ u ∈ F₁, ∃ s ∈ F₂, u * s = g

def AreConjugateDisjoint {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  ∀ g : G, ∀ k ∈ K, g * k * g⁻¹ ∈ H → k = 1

def AdmitsOvergroupExactFactorization {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  ∃ (G' : Type) (instG : Group G') (_ : Fintype G') (_ : DecidableEq G')
    (ι : let _ := instG; G →* G') (F₁ F₂ : @Subgroup G' instG),
    Function.Injective ι ∧ @IsExactFactorization G' instG F₁ F₂ ∧
    (∀ h ∈ H, ι h ∈ F₁) ∧ (∀ k ∈ K, ι k ∈ F₂)

def AdmitsTakeuchiKacCoidealModel {G : Type} [Group G] [Fintype G] (H K : Subgroup G) : Prop :=
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype K := Fintype.ofFinite K
  ∃ (G' : Type) (instG : Group G') (_ : Fintype G') (_ : DecidableEq G')
    (ι : let _ := instG; G →* G') (F₁ F₂ : @Subgroup G' instG)
    (A : KacAlgebra) (I J : LeftCoidealStarSubalgebra A) (pI pJ : A.Carrier),
    Function.Injective ι ∧ @IsExactFactorization G' instG F₁ F₂ ∧
    (∀ h ∈ H, ι h ∈ F₁) ∧ (∀ k ∈ K, ι k ∈ F₂) ∧
    A.dim = Fintype.card G' ∧
    I.IsContainedIn J ∧ 1 ≤ I.dim ∧
    J.dim = (Fintype.card H * Fintype.card K) * I.dim ∧
    I.IsHaarProjection pI ∧ J.IsHaarProjection pJ ∧
    A.haar pI = (I.dim : ℂ)⁻¹ ∧ A.haar pJ = (J.dim : ℂ)⁻¹ ∧
    A.haar pI / A.haar pJ = ((Fintype.card H * Fintype.card K : ℕ) : ℂ)

structure GroupGradedBimod (G : Type) [Group G] (L₁ L₂ : Subgroup G) where
  Idx : Type
  instFintype : Fintype Idx
  instDecidableEq : DecidableEq Idx
  grade : Idx → G
  actL : L₁ → Idx → Idx
  actL_one : ∀ i, actL 1 i = i
  actL_mul : ∀ a₁ a₂ i, actL (a₁ * a₂) i = actL a₁ (actL a₂ i)
  actL_grade : ∀ a i, grade (actL a i) = a.1 * grade i
  actR : L₂ → Idx → Idx
  actR_one : ∀ i, actR 1 i = i
  actR_mul : ∀ b₁ b₂ i, actR (b₁ * b₂) i = actR b₂ (actR b₁ i)
  actR_grade : ∀ b i, grade (actR b i) = grade i * b.1
  actL_actR : ∀ a b i, actL a (actR b i) = actR b (actL a i)
  proj : Idx → Idx → ℂ
  proj_idem : let _ := instFintype; ∀ i k, ∑ j : Idx, proj i j * proj j k = proj i k
  proj_adj : ∀ i j, star (proj i j) = proj j i
  proj_grade : ∀ i j, proj i j ≠ 0 → grade i = grade j
  proj_actL : ∀ a i j, proj (actL a i) (actL a j) = proj i j
  proj_actR : ∀ b i j, proj (actR b i) (actR b j) = proj i j

structure GroupGradedHom {G : Type} [Group G] {L₁ L₂ : Subgroup G}
    (E₁ E₂ : GroupGradedBimod G L₁ L₂) where
  mat : E₂.Idx → E₁.Idx → ℂ
  mat_proj_right : let _ := E₁.instFintype; ∀ j i, ∑ k : E₁.Idx, mat j k * E₁.proj k i = mat j i
  proj_mat_left : let _ := E₂.instFintype; ∀ j i, ∑ k : E₂.Idx, E₂.proj j k * mat k i = mat j i
  mat_grade : ∀ j i, mat j i ≠ 0 → E₂.grade j = E₁.grade i
  mat_actL : ∀ a j i, mat (E₂.actL a j) (E₁.actL a i) = mat j i
  mat_actR : ∀ b j i, mat (E₂.actR b j) (E₁.actR b i) = mat j i

def doubleCosetSet {G : Type} [Group G] (H K : Subgroup G) (g : G) : Set G :=
  { y : G | ∃ h ∈ H, ∃ k ∈ K, h * g * k = y }

def conjInterSubgroup {G : Type} [Group G] (H K : Subgroup G) (g : G) : Subgroup G :=
  H ⊓ K.map (MulEquiv.toMonoidHom (MulAut.conj g))

structure GroupSubgroup2Cat (G : Type) [Group G] [Fintype G] where
  cat : RigidCStar2Cat
  obj : Subgroup G → cat.Obj
  bimod : {L₁ L₂ : Subgroup G} → GroupGradedBimod G L₁ L₂ → cat.Hom1 (obj L₁) (obj L₂)
  hom : {L₁ L₂ : Subgroup G} → {E₁ E₂ : GroupGradedBimod G L₁ L₂} →
    GroupGradedHom E₁ E₂ → cat.Hom2 (bimod E₁) (bimod E₂)
  obj_bijective : Function.Bijective obj
  bimod_surjective : ∀ {L₁ L₂ : Subgroup G} (X : cat.Hom1 (obj L₁) (obj L₂)),
    ∃ E : GroupGradedBimod G L₁ L₂, cat.UnitarilyIso (bimod E) X
  hom_bijective : ∀ {L₁ L₂ : Subgroup G} (E₁ E₂ : GroupGradedBimod G L₁ L₂),
    Function.Bijective (@hom L₁ L₂ E₁ E₂)
  hom_id2 : ∀ {L₁ L₂ : Subgroup G} (E : GroupGradedBimod G L₁ L₂) (e : GroupGradedHom E E),
    (∀ j i, e.mat j i = E.proj j i) → hom e = cat.id2 (bimod E)
  hom_vcomp : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ E₃ : GroupGradedBimod G L₁ L₂}
    (f : GroupGradedHom E₁ E₂) (g : GroupGradedHom E₂ E₃) (fg : GroupGradedHom E₁ E₃),
    (let _ := E₂.instFintype; ∀ k i, fg.mat k i = ∑ j : E₂.Idx, g.mat k j * f.mat j i) →
    hom fg = cat.vcomp (hom f) (hom g)
  hom_dag : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ : GroupGradedBimod G L₁ L₂}
    (f : GroupGradedHom E₁ E₂) (fd : GroupGradedHom E₂ E₁),
    (∀ i j, fd.mat i j = star (f.mat j i)) → hom fd = cat.dag (hom f)
  hom_add : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ : GroupGradedBimod G L₁ L₂}
    (f g fg : GroupGradedHom E₁ E₂),
    (∀ j i, fg.mat j i = f.mat j i + g.mat j i) → hom fg = hom f + hom g
  hom_smul : ∀ {L₁ L₂ : Subgroup G} {E₁ E₂ : GroupGradedBimod G L₁ L₂}
    (z : ℂ) (f zf : GroupGradedHom E₁ E₂),
    (∀ j i, zf.mat j i = z * f.mat j i) → hom zf = z • hom f
  qdim_bimod : ∀ {L₁ L₂ : Subgroup G} (E : GroupGradedBimod G L₁ L₂)
    (i₁ : Fintype L₁) (i₂ : Fintype L₂),
    let _ := E.instFintype; let _ := i₁; let _ := i₂
    cat.qdim (bimod E) = (∑ i : E.Idx, (E.proj i i).re) /
        Real.sqrt ((Fintype.card L₁ : ℝ) * (Fintype.card L₂ : ℝ))
  one1_iso : ∀ (L : Subgroup G) (E : GroupGradedBimod G L L) (e : E.Idx ≃ L),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, e (E.actL a i) = a * e i) →
    (∀ b i, e (E.actR b i) = e i * b) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (cat.one1 (obj L)) (bimod E)
  comp1_iso : ∀ {L₁ L₂ L₃ : Subgroup G} (E₁ : GroupGradedBimod G L₁ L₂)
    (E₂ : GroupGradedBimod G L₂ L₃) (E₁₂ : GroupGradedBimod G L₁ L₃)
    (i₂ : Fintype L₂) (e : E₁₂.Idx ≃ E₁.Idx × E₂.Idx),
    (∀ p, E₁₂.grade p = E₁.grade (e p).1 * E₂.grade (e p).2) →
    (∀ a p, e (E₁₂.actL a p) = (E₁.actL a (e p).1, (e p).2)) →
    (∀ c p, e (E₁₂.actR c p) = ((e p).1, E₂.actR c (e p).2)) →
    (let _ := i₂; ∀ p q, E₁₂.proj p q = (Fintype.card L₂ : ℂ)⁻¹ *
      ∑ l : L₂, E₁.proj (e p).1 (E₁.actR l⁻¹ (e q).1) * E₂.proj (e p).2 (E₂.actL l (e q).2)) →
    cat.UnitarilyIso (cat.comp1 (bimod E₁) (bimod E₂)) (bimod E₁₂)
  conj1_iso : ∀ {L₁ L₂ : Subgroup G} (E : GroupGradedBimod G L₁ L₂)
    (Ec : GroupGradedBimod G L₂ L₁) (e : Ec.Idx ≃ E.Idx),
    (∀ i, Ec.grade i = (E.grade (e i))⁻¹) →
    (∀ b i, e (Ec.actL b i) = E.actR b⁻¹ (e i)) →
    (∀ a i, e (Ec.actR a i) = E.actL a⁻¹ (e i)) →
    (∀ i j, Ec.proj i j = star (E.proj (e i) (e j))) →
    cat.UnitarilyIso (cat.conj1 (bimod E)) (bimod Ec)
  res : {L₁ L₂ : Subgroup G} → L₂ ≤ L₁ → cat.Hom1 (obj L₁) (obj L₂)
  res_spec : ∀ {L₁ L₂ : Subgroup G} (hL : L₂ ≤ L₁) (E : GroupGradedBimod G L₁ L₂) (e : E.Idx ≃ L₁),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, e (E.actL a i) = a * e i) →
    (∀ b i, (e (E.actR b i)).1 = (e i).1 * b.1) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (bimod E) (res hL)
  ind : {L₁ L₂ : Subgroup G} → L₁ ≤ L₂ → cat.Hom1 (obj L₁) (obj L₂)
  ind_spec : ∀ {L₁ L₂ : Subgroup G} (hL : L₁ ≤ L₂) (E : GroupGradedBimod G L₁ L₂) (e : E.Idx ≃ L₂),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, (e (E.actL a i)).1 = a.1 * (e i).1) →
    (∀ b i, e (E.actR b i) = e i * b) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (bimod E) (ind hL)
  bh_nonzero : ∀ (H K : Subgroup G),
    cat.IsNonzero1 (cat.comp1 (res (bot_le : ⊥ ≤ H)) (ind (bot_le : ⊥ ≤ K)))
  bhTrivOdd : (H K : Subgroup G) → G → cat.Hom1 (obj H) (obj K)
  bhTrivOdd_spec : ∀ (H K : Subgroup G) (g : G) (E : GroupGradedBimod G H K)
    (e : E.Idx ≃ { y : G // y ∈ doubleCosetSet H K g }),
    (∀ i, E.grade i = (e i).1) →
    (∀ a i, (e (E.actL a i)).1 = a.1 * (e i).1) →
    (∀ b i, (e (E.actR b i)).1 = (e i).1 * b.1) →
    (∀ i j, (i = j → E.proj i j = 1) ∧ (i ≠ j → E.proj i j = 0)) →
    cat.UnitarilyIso (bimod E) (bhTrivOdd H K g)

def GroupSubgroup2Cat.bischHaagerupSubfactor {G : Type} [Group G] [Fintype G]
    (U : GroupSubgroup2Cat G) (H K : Subgroup G) : SubfactorInclusion U.cat :=
  ⟨U.obj H, U.obj K, U.cat.comp1 (U.res bot_le) (U.ind bot_le), U.bh_nonzero H K⟩

def GroupSubgroup2Cat.s3D5Subfactor (U : GroupSubgroup2Cat (Equiv.Perm (Fin 3))) :
    SubfactorInclusion U.cat :=
  U.bischHaagerupSubfactor (Subgroup.zpowers (Equiv.swap 0 1)) (Subgroup.zpowers (Equiv.swap 1 2))

def GroupSubgroup2Cat.dihedralBischHaagerup {m : ℕ} [NeZero m]
    (U : GroupSubgroup2Cat (DihedralGroup m)) : SubfactorInclusion U.cat :=
  U.bischHaagerupSubfactor (Subgroup.zpowers (DihedralGroup.sr 0))
    (Subgroup.zpowers (DihedralGroup.sr 1))

theorem kacCoideal_odd_fpdim_quantization (C : RigidCStar2Cat) (S : SubfactorInclusion C)
    (hkac : S.IsKacCoideal) :
    (∀ (k : ℕ) (Y : C.Hom1 S.N S.M), C.IsNonzero1 Y → C.IsSubobject Y (S.altOdd k) →
      (∃ m : ℕ, 1 ≤ m ∧ C.qdim Y = (m : ℝ) * C.qdim S.gen) ∧
      C.qdim S.gen ≤ C.qdim Y ∧ S.index ≤ C.qdim Y ^ 2) ∧
    (∀ (k : ℕ) (e : C.Hom2 (S.altOdd k) (S.altOdd k)),
      C.IsOrthogonalProj e → e ≠ 0 →
      ∃ m : ℕ, 1 ≤ m ∧ S.HasOddMarkovTrace k e ((m : ℂ) / (S.index : ℂ) ^ k)) ∧
    (∀ (n D r : ℕ) (ks : Fin r → ℕ) (Ys : Fin r → C.Hom1 S.N S.M),
      S.index = (n : ℝ) →
      (∀ i, C.IsNonzero1 (Ys i) ∧ C.IsSubobject (Ys i) (S.altOdd (ks i))) →
      (∑ i : Fin r, C.qdim (Ys i) ^ 2) = (D : ℝ) →
      n ∣ D ∧ n * r ≤ D) := by sorry

theorem kacCoideal_even_integrality_and_index_four_exclusion (C : RigidCStar2Cat)
    (S : SubfactorInclusion C) :
    (S.IsKacCoideal → ∀ (k : ℕ) (Z : C.Hom1 S.N S.N),
      C.IsNonzero1 Z → C.IsSubobject Z (S.altEven k) →
      (∃ q : ℚ, 0 < q ∧ C.qdim Z = (q : ℝ)) ∧
      (IsIntegral ℤ (C.qdim Z) → ∃ d : ℕ, 1 ≤ d ∧ C.qdim Z = (d : ℝ))) ∧
    (S.index = 4 →
      ((∃ (k : ℕ) (Y : C.Hom1 S.N S.M),
          C.IsNonzero1 Y ∧ C.IsSubobject Y (S.altOdd k) ∧ C.qdim Y < 2) ∨
       (∃ (k r : ℕ) (ks : Fin r → ℕ) (Ys : Fin r → C.Hom1 S.N S.M),
          (∀ i, C.IsNonzero1 (Ys i) ∧ C.IsSubobject (Ys i) (S.altOdd (ks i))) ∧
          (∑ i : Fin r, C.qdim (Ys i) ^ 2) = ((2 * (2 * k + 1) : ℕ) : ℝ))) →
      ¬ S.IsKacCoideal) := by sorry

theorem not_mathoverflow_179838 :
    (Nonempty (GroupSubgroup2Cat (Equiv.Perm (Fin 3))) ∧
     ∀ U : GroupSubgroup2Cat (Equiv.Perm (Fin 3)),
       let S := U.s3D5Subfactor
       S.IsIrreducible ∧ S.HasDepthAtMost 3 ∧ ¬ S.HasDepthAtMost 2 ∧
       S.IsFiniteDepth ∧ S.index = 4 ∧ S.HasIntegerIndex ∧
       (∃ Y : U.cat.Hom1 S.N S.M, U.cat.IsSimple1 Y ∧ U.cat.IsSubobject Y (S.altOdd 1) ∧
         U.cat.qdim Y = 1 ∧
         U.cat.UnitarilyIso (U.cat.comp1 Y (U.cat.conj1 Y)) (U.cat.one1 S.N)) ∧
       (∃ e : U.cat.Hom2 (S.altOdd 1) (S.altOdd 1),
         U.cat.IsOrthogonalProj e ∧ e ≠ 0 ∧ S.HasOddMarkovTrace 1 e ((1 : ℂ) / 8)) ∧
       ¬ S.IsKacCoideal) ∧
    ¬ (∀ (C : RigidCStar2Cat) (S : SubfactorInclusion C),
        S.IsIrreducible → S.IsFiniteDepth → S.HasIntegerIndex → S.IsKacCoideal) := by sorry

theorem small_integer_indices_and_minimality :
    (∀ (C : RigidCStar2Cat) (S : SubfactorInclusion C),
      S.IsIrreducible → (S.index = 1 ∨ S.index = 2) →
      S.IsDepthAtMostTwo ∧ S.IsKacCoideal) ∧
    (∃ (C₁ C₂ : RigidCStar2Cat) (S₁ : SubfactorInclusion C₁) (S₂ : SubfactorInclusion C₂),
      S₁.IsIrreducible ∧ S₁.IsFiniteDepth ∧ S₁.index = 3 ∧
        S₁.IsDepthAtMostTwo ∧ S₁.IsKacCoideal ∧
      S₂.IsIrreducible ∧ S₂.IsFiniteDepth ∧ S₂.index = 3 ∧
        ¬ S₂.IsDepthAtMostTwo ∧ S₂.IsKacCoideal) ∧
    (∃ (C : RigidCStar2Cat) (S : SubfactorInclusion C),
      S.IsIrreducible ∧ S.IsFiniteDepth ∧ S.index = 4 ∧ ¬ S.IsKacCoideal) := by sorry

theorem takeuchi_kacCoideal_of_exactFactorization (G : Type) [Group G] [Fintype G]
    (F₁ F₂ H K : Subgroup G) (hF : IsExactFactorization F₁ F₂) (hH : H ≤ F₁) (hK : K ≤ F₂) :
    let _ : Fintype F₁ := Fintype.ofFinite F₁
    let _ : Fintype F₂ := Fintype.ofFinite F₂
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype K := Fintype.ofFinite K
    (Nonempty (GroupSubgroup2Cat G) ∧
     ∀ U : GroupSubgroup2Cat G,
       (U.bischHaagerupSubfactor H K).IsIntermediateOfIrreducibleDepthTwo) ∧
    ∃ (A : KacAlgebra) (I J : LeftCoidealStarSubalgebra A) (pI pJ : A.Carrier),
      A.dim = Fintype.card F₁ * Fintype.card F₂ ∧ A.dim = Fintype.card G ∧
      I.IsContainedIn J ∧ I.dim = Fintype.card F₂ / Fintype.card K ∧ 1 ≤ I.dim ∧
      J.dim = Fintype.card H * Fintype.card F₂ ∧
      J.dim = (Fintype.card H * Fintype.card K) * I.dim ∧
      I.IsHaarProjection pI ∧ J.IsHaarProjection pJ ∧
      A.haar pI = (I.dim : ℂ)⁻¹ ∧ A.haar pJ = (J.dim : ℂ)⁻¹ ∧
      A.haar pI / A.haar pJ = ((Fintype.card H * Fintype.card K : ℕ) : ℂ) ∧
      ((∃ s ∈ F₂, ∃ k ∈ K, s * k * s⁻¹ ∉ K) →
        ¬ I.IsSubbialgebra ∧ ¬ I.IsHopfStarSubalgebra) ∧
      ((∃ h ∈ H, ∃ s ∈ F₂, ∀ t ∈ F₂, ∀ h' ∈ H, h * s ≠ t * h') →
        ¬ J.IsSubbialgebra ∧ ¬ J.IsHopfStarSubalgebra) := by sorry

theorem bischHaagerup_odd_simple_dimensions (G : Type) [Group G] [Fintype G]
    (H K : Subgroup G) (hsup : H ⊔ K = ⊤) (hdisj : H ⊓ K = ⊥) :
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype K := Fintype.ofFinite K
    Nonempty (GroupSubgroup2Cat G) ∧
    ∀ U : GroupSubgroup2Cat G,
      let S := U.bischHaagerupSubfactor H K
      S.IsIrreducible ∧ S.IsFiniteDepth ∧
      S.index = ((Fintype.card H * Fintype.card K : ℕ) : ℝ) ∧
      S.HasIntegerIndex ∧
      ∀ g : G,
        let _ : Fintype (conjInterSubgroup H K g) := Fintype.ofFinite _
        U.cat.IsSimple1 (U.bhTrivOdd H K g) ∧
        (∃ k : ℕ, U.cat.IsSubobject (U.bhTrivOdd H K g) (S.altOdd k)) ∧
        U.cat.qdim (U.bhTrivOdd H K g) =
          Real.sqrt ((Fintype.card H : ℝ) * (Fintype.card K : ℝ)) /
            (Fintype.card (conjInterSubgroup H K g) : ℝ) := by sorry

theorem bischHaagerup_kacCoideal_iff (G : Type) [Group G] [Fintype G]
    (H K : Subgroup G) (hsup : H ⊔ K = ⊤) :
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype K := Fintype.ofFinite K
    Nonempty (GroupSubgroup2Cat G) ∧
    ∀ U : GroupSubgroup2Cat G,
      let S := U.bischHaagerupSubfactor H K
      let P_quant := ∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
        U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) →
        ∃ m : ℕ, 1 ≤ m ∧ U.cat.qdim Y = (m : ℝ) * U.cat.qdim S.gen
      let P_lb := ∀ (k : ℕ) (Y : U.cat.Hom1 S.N S.M),
        U.cat.IsNonzero1 Y → U.cat.IsSubobject Y (S.altOdd k) → U.cat.qdim S.gen ≤ U.cat.qdim Y
      (S.IsKacCoideal ↔ P_quant) ∧
      (P_quant ↔ P_lb) ∧
      (P_lb ↔ AreConjugateDisjoint H K) ∧
      (AreConjugateDisjoint H K ↔ AdmitsOvergroupExactFactorization H K) ∧
      (AdmitsOvergroupExactFactorization H K ↔ AdmitsTakeuchiKacCoidealModel H K) ∧
      (S.IsKacCoideal → Fintype.card H * Fintype.card K ∣ Fintype.card G) := by sorry

theorem dihedral_index4_kacCoideal_dichotomy :
    (∀ (m : ℕ) [NeZero m], 2 ≤ m →
      Nonempty (GroupSubgroup2Cat (DihedralGroup m)) ∧
      ∀ U : GroupSubgroup2Cat (DihedralGroup m),
        U.dihedralBischHaagerup.IsIrreducible ∧
        U.dihedralBischHaagerup.IsFiniteDepth ∧
        U.dihedralBischHaagerup.index = 4 ∧
        (U.dihedralBischHaagerup.IsKacCoideal ↔ Even m)) ∧
    (∀ (k : ℕ) [NeZero (2 * k)], 1 ≤ k →
      (Nonempty (GroupSubgroup2Cat (DihedralGroup (2 * k))) ∧
       ∀ U : GroupSubgroup2Cat (DihedralGroup (2 * k)),
         U.dihedralBischHaagerup.IsIntermediateOfIrreducibleDepthTwo) ∧
      ∃ (A : KacAlgebra) (I J : LeftCoidealStarSubalgebra A) (pI pJ : A.Carrier),
        A.dim = 4 * k ∧ I.IsContainedIn J ∧ I.dim = 1 ∧ J.dim = 4 ∧
        I.IsHaarProjection pI ∧ J.IsHaarProjection pJ ∧
        A.haar pI = 1 ∧ A.haar pJ = (4 : ℂ)⁻¹ ∧
        (2 ≤ k → ¬ J.IsSubbialgebra ∧ ¬ J.IsHopfStarSubalgebra)) := by sorry

theorem exists_nonKacCoideal_bischHaagerup_iff_not_squarefree (n : ℕ) (hn : 1 ≤ n) :
    (∃ (G : Type) (iG : Group G) (iF : Fintype G) (U : @GroupSubgroup2Cat G iG iF)
        (H K : @Subgroup G iG),
      H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧
      (U.bischHaagerupSubfactor H K).IsIrreducible ∧
      (U.bischHaagerupSubfactor H K).IsFiniteDepth ∧
      (U.bischHaagerupSubfactor H K).index = (n : ℝ) ∧
      ¬ (U.bischHaagerupSubfactor H K).IsKacCoideal) ↔
    ¬ Squarefree n := by sorry

theorem a5_overgroup_factorization_strictly_necessary :
    Nonempty (GroupSubgroup2Cat (alternatingGroup (Fin 5))) ∧
    ∃ H K : Subgroup (alternatingGroup (Fin 5)),
      let _ : Fintype H := Fintype.ofFinite H
      let _ : Fintype K := Fintype.ofFinite K
      H ⊔ K = ⊤ ∧ H ⊓ K = ⊥ ∧
      Fintype.card H = 4 ∧ Fintype.card K = 3 ∧
      AreConjugateDisjoint H K ∧
      AdmitsOvergroupExactFactorization H K ∧
      AdmitsTakeuchiKacCoidealModel H K ∧
      (∀ U : GroupSubgroup2Cat (alternatingGroup (Fin 5)),
        let S := U.bischHaagerupSubfactor H K
        S.IsIrreducible ∧ S.IsFiniteDepth ∧ S.index = 12 ∧ S.IsKacCoideal) ∧
      ¬ ∃ F₁ F₂ : Subgroup (alternatingGroup (Fin 5)),
          IsExactFactorization F₁ F₂ ∧ H ≤ F₁ ∧ K ≤ F₂ := by sorry

end Mathoverflow179838

end
