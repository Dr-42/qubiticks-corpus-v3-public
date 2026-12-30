import Qubiticks.Era0.Strata0_Bitic.BT3b_Lift_Proofs
import Qubiticks.Era0.Strata1_Qubitic.QB2_Entropy_Proofs

/-!
  Core • RingKit — a reflective polynomial normalizer for the corpus's rings.

  The corpus proves its polynomial identities by hand, one qEq_trans chain at a time,
  and the three-by-three determinant identities are the expensive ones.  This module
  replaces that labour with a normalizer: two expressions of the ring language are
  equal whenever their normal forms are the same list, and the normal form is computed
  by the kernel, so ring_eq applied to rfl closes an identity by reflection.

  Nothing here is a block: the module carries no block annotation and no statement
  card, and it is not part of any locked spec.

  A SetoidRing is the corpus's ring of shares together with the laws its proofs
  actually use: a setoid equality, the ring operations, an integer embedding and the
  commutative-ring axioms.  ratRing and gaussRing instantiate it on RatV3 and on
  GaussianRat, which is what BO.0 and every later tier compute in.
-/

set_option maxHeartbeats 1000000

namespace Qubiticks

namespace RingKit

/-! ## The ring signature -/

/-- The operations and laws of a commutative ring read through a setoid equality. -/
structure SetoidRing (α : Type) where
  eq : α → α → Prop
  refl : ∀ a : α, eq a a
  symm : ∀ {a b : α}, eq a b → eq b a
  trans : ∀ {a b c : α}, eq a b → eq b c → eq a c
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  sub : α → α → α
  mul : α → α → α
  ofInt : Int → α
  congrAdd : ∀ {a a' b b' : α}, eq a a' → eq b b' → eq (add a b) (add a' b')
  congrNeg : ∀ {a a' : α}, eq a a' → eq (neg a) (neg a')
  congrMul : ∀ {a a' b b' : α}, eq a a' → eq b b' → eq (mul a b) (mul a' b')
  subDef : ∀ a b : α, eq (sub a b) (add a (neg b))
  ofIntZero : eq (ofInt 0) zero
  ofIntOne : eq (ofInt 1) one
  ofIntAdd : ∀ a b : Int, eq (ofInt (a + b)) (add (ofInt a) (ofInt b))
  ofIntMul : ∀ a b : Int, eq (ofInt (a * b)) (mul (ofInt a) (ofInt b))
  ofIntNeg : ∀ a : Int, eq (ofInt (-a)) (neg (ofInt a))
  addComm : ∀ a b : α, eq (add a b) (add b a)
  addAssoc : ∀ a b c : α, eq (add (add a b) c) (add a (add b c))
  addZero : ∀ a : α, eq (add a zero) a
  addNeg : ∀ a : α, eq (add a (neg a)) zero
  mulComm : ∀ a b : α, eq (mul a b) (mul b a)
  mulAssoc : ∀ a b c : α, eq (mul (mul a b) c) (mul a (mul b c))
  mulOne : ∀ a : α, eq (mul a one) a
  mulZero : ∀ a : α, eq (mul a zero) zero
  leftDistrib : ∀ a b c : α, eq (mul a (add b c)) (add (mul a b) (mul a c))

namespace SetoidRing

variable {α : Type}

/-! ## Derived ring lemmas -/

theorem zeroAdd (R : SetoidRing α) (a : α) : R.eq (R.add R.zero a) a :=
  R.trans (R.addComm R.zero a) (R.addZero a)

theorem mulZeroL (R : SetoidRing α) (a : α) : R.eq (R.mul R.zero a) R.zero :=
  R.trans (R.mulComm R.zero a) (R.mulZero a)

theorem mulOneL (R : SetoidRing α) (a : α) : R.eq (R.mul R.one a) a :=
  R.trans (R.mulComm R.one a) (R.mulOne a)

theorem addLeftComm (R : SetoidRing α) (a b c : α) :
    R.eq (R.add a (R.add b c)) (R.add b (R.add a c)) :=
  R.trans (R.symm (R.addAssoc a b c))
    (R.trans (R.congrAdd (R.addComm a b) (R.refl c)) (R.addAssoc b a c))

theorem rightDistrib (R : SetoidRing α) (a b c : α) :
    R.eq (R.mul (R.add a b) c) (R.add (R.mul a c) (R.mul b c)) :=
  R.trans (R.mulComm (R.add a b) c)
    (R.trans (R.leftDistrib c a b)
      (R.congrAdd (R.mulComm c a) (R.mulComm c b)))

theorem add4 (R : SetoidRing α) (a b c d : α) :
    R.eq (R.add (R.add a b) (R.add c d)) (R.add (R.add a c) (R.add b d)) :=
  R.trans (R.addAssoc a b (R.add c d))
    (R.trans (R.congrAdd (R.refl a) (addLeftComm R b c d))
      (R.symm (R.addAssoc a c (R.add b d))))

theorem swapMulMid (R : SetoidRing α) (a x y : α) :
    R.eq (R.mul a (R.mul x y)) (R.mul x (R.mul a y)) :=
  R.trans (R.symm (R.mulAssoc a x y))
    (R.trans (R.congrMul (R.mulComm a x) (R.refl y)) (R.mulAssoc x a y))

theorem mid4 (R : SetoidRing α) (a b c d : α) :
    R.eq (R.mul (R.mul a b) (R.mul c d)) (R.mul (R.mul a c) (R.mul b d)) :=
  R.trans (R.mulAssoc a b (R.mul c d))
    (R.trans (R.congrMul (R.refl a) (R.symm (R.mulAssoc b c d)))
      (R.trans (R.congrMul (R.refl a) (R.congrMul (R.mulComm b c) (R.refl d)))
        (R.trans (R.congrMul (R.refl a) (R.mulAssoc c b d))
          (R.symm (R.mulAssoc a c (R.mul b d))))))

theorem negEqOfAdd (R : SetoidRing α) {a b : α} (h : R.eq (R.add a b) R.zero) :
    R.eq b (R.neg a) :=
  R.trans (R.symm (R.addZero b))
    (R.trans (R.congrAdd (R.refl b) (R.symm (R.addNeg a)))
      (R.trans (R.symm (R.addAssoc b a (R.neg a)))
        (R.trans (R.congrAdd (R.addComm b a) (R.refl (R.neg a)))
          (R.trans (R.congrAdd h (R.refl (R.neg a))) (zeroAdd R (R.neg a))))))

theorem negMulL (R : SetoidRing α) (a b : α) :
    R.eq (R.mul (R.neg a) b) (R.neg (R.mul a b)) :=
  negEqOfAdd R
    (R.trans (R.symm (rightDistrib R a (R.neg a) b))
      (R.trans (R.congrMul (R.addNeg a) (R.refl b)) (mulZeroL R b)))

theorem negMulR (R : SetoidRing α) (a b : α) :
    R.eq (R.mul a (R.neg b)) (R.neg (R.mul a b)) :=
  R.trans (R.mulComm a (R.neg b))
    (R.trans (negMulL R b a) (R.congrNeg (R.mulComm b a)))

/-! ## Natural powers -/

/-- The natural powers of a ring element. -/
def powNat (R : SetoidRing α) (a : α) : Nat → α
  | 0 => R.one
  | n + 1 => R.mul a (powNat R a n)

theorem powNat_one (R : SetoidRing α) (a : α) : R.eq (powNat R a 1) a := R.mulOne a

theorem powNat_add (R : SetoidRing α) (a : α) (n : Nat) :
    ∀ m : Nat, R.eq (powNat R a (n + m)) (R.mul (powNat R a n) (powNat R a m))
  | 0 => R.symm (R.mulOne (powNat R a n))
  | m + 1 =>
    R.trans (R.congrMul (R.refl a) (powNat_add R a n m))
      (swapMulMid R a (powNat R a n) (powNat R a m))

end SetoidRing

/-! ## The expression language -/

/-- The ring expressions the normalizer reads. -/
inductive RExpr where
  | const (k : Int)
  | var (i : Nat)
  | add (a b : RExpr)
  | neg (a : RExpr)
  | sub (a b : RExpr)
  | mul (a b : RExpr)

/-- A monomial is a list of exponents, one per variable, trailing zeros dropped. -/
abbrev Mon := List Nat

/-- A polynomial is a list of coefficients and monomials, ordered by mCmp. -/
abbrev Poly := List (Int × Mon)

/-- The product of two monomials is the pointwise sum of their exponents. -/
def mMul : Mon → Mon → Mon
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: mMul as bs

/-- The comparison of two natural numbers. -/
def natCmp (a b : Nat) : Ordering :=
  if a < b then Ordering.lt else if b < a then Ordering.gt else Ordering.eq

/-- The lexicographic comparison of two monomials. -/
def mCmp : Mon → Mon → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | a :: as, b :: bs =>
      match natCmp a b with
      | Ordering.eq => mCmp as bs
      | o => o

/-- Insert one term into an ordered polynomial. -/
def pIns (c : Int) (m : Mon) : Poly → Poly
  | [] => if c = 0 then [] else [(c, m)]
  | (c', m') :: p =>
      if c = 0 then (c', m') :: p
      else
        match mCmp m m' with
        | Ordering.lt => (c, m) :: ((c', m') :: p)
        | Ordering.gt => (c', m') :: pIns c m p
        | Ordering.eq => if c + c' = 0 then p else (c + c', m') :: p

/-- The sum of two ordered polynomials. -/
def pAdd (p q : Poly) : Poly :=
  q.foldl (fun acc x => pIns x.1 x.2 acc) p

/-- The negation of an ordered polynomial. -/
def pNeg (p : Poly) : Poly := p.map (fun x => (-x.1, x.2))

/-- One polynomial scaled by a coefficient and a monomial. -/
def mScale (c : Int) (m : Mon) (p : Poly) : Poly :=
  p.map (fun x => (c * x.1, mMul m x.2))

/-- The product of two ordered polynomials. -/
def pMul (p q : Poly) : Poly :=
  q.foldl (fun acc x => pAdd acc (mScale x.1 x.2 p)) []

/-- The normal form of an expression. -/
def normR : RExpr → Poly
  | RExpr.const k => if k = 0 then [] else [(k, [])]
  | RExpr.var i => [(1, List.replicate i 0 ++ [1])]
  | RExpr.add a b => pAdd (normR a) (normR b)
  | RExpr.neg a => pNeg (normR a)
  | RExpr.sub a b => pAdd (normR a) (pNeg (normR b))
  | RExpr.mul a b => pMul (normR a) (normR b)

/-! ## Kernel checks of the normal form -/

example : normR (RExpr.add (RExpr.var 0) (RExpr.var 1)) = [(1, [0, 1]), (1, [1])] := rfl

example : normR (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 0))
    = [(1, [1, 1]), (1, [2])] := rfl

example : normR (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))
    = normR (RExpr.var 0) := rfl

example : normR (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))
    = normR (RExpr.add (RExpr.var 0) (RExpr.const 0)) := rfl


/-! ## Evaluation -/

/-- The value of a monomial read from the given variable index. -/
def evalMonAt {α : Type} (R : SetoidRing α) (env : Nat → α) : Nat → Mon → α
  | _, [] => R.one
  | i, e :: es => R.mul (SetoidRing.powNat R (env i) e) (evalMonAt R env (i + 1) es)

/-- The value of a monomial. -/
def evalMon {α : Type} (R : SetoidRing α) (env : Nat → α) (m : Mon) : α :=
  evalMonAt R env 0 m

/-- The value of one term. -/
def evalTerm {α : Type} (R : SetoidRing α) (env : Nat → α) (t : Int × Mon) : α :=
  R.mul (R.ofInt t.1) (evalMon R env t.2)

/-- The value of a polynomial. -/
def evalPoly {α : Type} (R : SetoidRing α) (env : Nat → α) : Poly → α
  | [] => R.zero
  | t :: rest => R.add (evalTerm R env t) (evalPoly R env rest)

/-- The value of an expression. -/
def evalR {α : Type} (R : SetoidRing α) (env : Nat → α) : RExpr → α
  | RExpr.const k => R.ofInt k
  | RExpr.var i => env i
  | RExpr.add a b => R.add (evalR R env a) (evalR R env b)
  | RExpr.neg a => R.neg (evalR R env a)
  | RExpr.sub a b => R.sub (evalR R env a) (evalR R env b)
  | RExpr.mul a b => R.mul (evalR R env a) (evalR R env b)

namespace SetoidRing

variable {α : Type}

theorem negAdd (R : SetoidRing α) (a b : α) :
    R.eq (R.neg (R.add a b)) (R.add (R.neg a) (R.neg b)) :=
  R.symm (negEqOfAdd R
    (R.trans (add4 R a b (R.neg a) (R.neg b))
      (R.trans (R.congrAdd (R.addNeg a) (R.addNeg b)) (zeroAdd R R.zero))))

theorem negZero (R : SetoidRing α) : R.eq (R.neg R.zero) R.zero :=
  R.trans (R.symm (zeroAdd R (R.neg R.zero))) (R.addNeg R.zero)

end SetoidRing

/-! ## The monomial comparison is injective -/

theorem natCmp_eq {a b : Nat} (h : natCmp a b = Ordering.eq) : a = b := by
  dsimp only [natCmp] at h
  split at h
  next _ => exact absurd h (by decide)
  next hn1 =>
    split at h
    next _ => exact absurd h (by decide)
    next hn2 =>
      have h1 : ¬ (a < b) := hn1
      have h2 : ¬ (b < a) := hn2
      omega

theorem mCmp_eq : ∀ (a b : Mon), mCmp a b = Ordering.eq → a = b
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => absurd h (by decide : ¬ (Ordering.lt = Ordering.eq))
  | _ :: _, [] => fun h => absurd h (by decide : ¬ (Ordering.gt = Ordering.eq))
  | x :: xs, y :: ys => fun h => by
      have h' : (match natCmp x y with
        | Ordering.eq => mCmp xs ys
        | o => o) = Ordering.eq := h
      split at h'
      next ho =>
        have hxy : x = y := natCmp_eq ho
        have hxs : xs = ys := mCmp_eq xs ys h'
        rw [hxy, hxs]
      next ho =>
        have hne : ¬ (natCmp x y = Ordering.eq) := fun hc => by rw [hc] at ho; exact absurd ho (by decide)
        exact absurd h' hne



/-! ## Evaluation of the normal form -/

theorem evalMonAt_mMul {α : Type} (R : SetoidRing α) (env : Nat → α) :
    ∀ (i : Nat) (a b : Mon),
      R.eq (evalMonAt R env i (mMul a b))
        (R.mul (evalMonAt R env i a) (evalMonAt R env i b))
  | i, [], b => R.symm (SetoidRing.mulOneL R (evalMonAt R env i b))
  | i, e :: es, [] => R.symm (R.mulOne (evalMonAt R env i (e :: es)))
  | i, e :: es, f :: fs =>
      R.trans
        (R.congrMul (SetoidRing.powNat_add R (env i) e f)
          (evalMonAt_mMul R env (i + 1) es fs))
        (R.symm (SetoidRing.mid4 R (SetoidRing.powNat R (env i) e)
          (evalMonAt R env (i + 1) es) (SetoidRing.powNat R (env i) f)
          (evalMonAt R env (i + 1) fs)))

theorem evalMonAt_var {α : Type} (R : SetoidRing α) (env : Nat → α) :
    ∀ (i j : Nat), R.eq (evalMonAt R env j (List.replicate i 0 ++ [1])) (env (j + i))
  | 0, j =>
      R.trans (R.congrMul (SetoidRing.powNat_one R (env j)) (R.refl R.one))
        (R.mulOne (env (j + 0)))
  | i + 1, j => by
      have h1 : R.eq (evalMonAt R env (j + 1) (List.replicate i 0 ++ [1]))
          (env ((j + 1) + i)) := evalMonAt_var R env i (j + 1)
      have hidx : (j + 1) + i = j + (i + 1) := by omega
      rw [hidx] at h1
      show R.eq (R.mul (SetoidRing.powNat R (env j) 0)
        (evalMonAt R env (j + 1) (List.replicate i 0 ++ [1]))) (env (j + (i + 1)))
      exact R.trans (R.congrMul (R.refl _) h1)
        (SetoidRing.mulOneL R (env (j + (i + 1))))

theorem evalPoly_pIns {α : Type} (R : SetoidRing α) (env : Nat → α) (c : Int) (m : Mon) :
    ∀ p : Poly,
      R.eq (evalPoly R env (pIns c m p))
        (R.add (R.mul (R.ofInt c) (evalMon R env m)) (evalPoly R env p)) := by
  intro p
  cases p with
  | nil =>
      show R.eq (evalPoly R env (if c = 0 then ([] : Poly) else [(c, m)]))
        (R.add (R.mul (R.ofInt c) (evalMon R env m)) R.zero)
      split
      next hc =>
        subst hc
        exact R.trans (R.symm (SetoidRing.zeroAdd R R.zero))
          (R.congrAdd (R.symm (R.trans (R.congrMul R.ofIntZero (R.refl (evalMon R env m)))
            (SetoidRing.mulZeroL R (evalMon R env m)))) (R.refl R.zero))
      next hc => exact R.refl _
  | cons t rest =>
      cases t with
      | mk c' m' =>
          show R.eq (evalPoly R env (if c = 0 then ((c', m') :: rest) else
            match mCmp m m' with
            | Ordering.lt => (c, m) :: ((c', m') :: rest)
            | Ordering.gt => (c', m') :: pIns c m rest
            | Ordering.eq => if c + c' = 0 then rest else (c + c', m') :: rest))
            (R.add (R.mul (R.ofInt c) (evalMon R env m))
              (R.add (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env rest)))
          split
          next hc =>
            subst hc
            exact R.trans (R.symm (SetoidRing.zeroAdd R
                (R.add (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env rest))))
              (R.congrAdd (R.symm (R.trans (R.congrMul R.ofIntZero (R.refl (evalMon R env m)))
                (SetoidRing.mulZeroL R (evalMon R env m)))) (R.refl _))
          next hc =>
            split
            next hlt => exact R.refl _
            next hgt =>
              refine R.trans (R.congrAdd (R.refl (R.mul (R.ofInt c') (evalMon R env m')))
                (evalPoly_pIns R env c m rest)) ?_
              exact SetoidRing.addLeftComm R (R.mul (R.ofInt c') (evalMon R env m'))
                (R.mul (R.ofInt c) (evalMon R env m)) (evalPoly R env rest)
            next heq =>
              have hmm : m = m' := mCmp_eq m m' heq
              subst hmm
              split
              next hz =>
                have hzc : R.eq (R.add (R.mul (R.ofInt c) (evalMon R env m))
                    (R.mul (R.ofInt c') (evalMon R env m))) R.zero :=
                  R.trans (R.symm (SetoidRing.rightDistrib R (R.ofInt c) (R.ofInt c')
                      (evalMon R env m)))
                    (R.trans (R.congrMul (R.symm (R.ofIntAdd c c')) (R.refl _))
                      (R.trans (R.congrMul (by rw [hz]; exact R.ofIntZero) (R.refl _))
                        (SetoidRing.mulZeroL R (evalMon R env m))))
                exact R.trans (R.symm (SetoidRing.zeroAdd R (evalPoly R env rest)))
                  (R.trans (R.congrAdd (R.symm hzc) (R.refl (evalPoly R env rest)))
                    (R.addAssoc _ _ _))
              next hnz =>
                refine R.trans (R.congrAdd (R.trans
                  (R.congrMul (R.ofIntAdd c c') (R.refl (evalMon R env m)))
                  (SetoidRing.rightDistrib R (R.ofInt c) (R.ofInt c') (evalMon R env m)))
                  (R.refl _)) ?_
                exact R.addAssoc (R.mul (R.ofInt c) (evalMon R env m))
                  (R.mul (R.ofInt c') (evalMon R env m)) (evalPoly R env rest)

theorem evalPoly_fold_pIns {α : Type} (R : SetoidRing α) (env : Nat → α) (p : Poly) :
    ∀ q : Poly, R.eq (evalPoly R env (q.foldl (fun acc x => pIns x.1 x.2 acc) p))
      (R.add (evalPoly R env p) (evalPoly R env q)) := by
  intro q
  induction q generalizing p with
  | nil => exact R.symm (R.addZero (evalPoly R env p))
  | cons t rest ih =>
      show R.eq (evalPoly R env (rest.foldl (fun acc x => pIns x.1 x.2 acc) (pIns t.1 t.2 p)))
        (R.add (evalPoly R env p) (R.add (evalTerm R env t) (evalPoly R env rest)))
      refine R.trans (ih (pIns t.1 t.2 p)) ?_
      refine R.trans (R.congrAdd (evalPoly_pIns R env t.1 t.2 p) (R.refl _)) ?_
      exact R.trans (R.congrAdd (R.addComm (evalTerm R env t) (evalPoly R env p)) (R.refl _))
        (R.addAssoc (evalPoly R env p) (evalTerm R env t) (evalPoly R env rest))

theorem evalPoly_mScale {α : Type} (R : SetoidRing α) (env : Nat → α) (c : Int) (m : Mon) :
    ∀ p : Poly, R.eq (evalPoly R env (mScale c m p))
      (R.mul (R.mul (R.ofInt c) (evalMon R env m)) (evalPoly R env p)) := by
  intro p
  induction p with
  | nil => exact R.symm (R.mulZero _)
  | cons t rest ih =>
      cases t with
      | mk c' m' =>
          show R.eq (R.add (R.mul (R.ofInt (c * c')) (evalMon R env (mMul m m')))
            (evalPoly R env (mScale c m rest)))
            (R.mul (R.mul (R.ofInt c) (evalMon R env m))
              (R.add (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env rest)))
          have h1 : R.eq (R.mul (R.ofInt (c * c')) (evalMon R env (mMul m m')))
              (R.mul (R.mul (R.ofInt c) (evalMon R env m))
                (R.mul (R.ofInt c') (evalMon R env m'))) :=
            R.trans (R.congrMul (R.ofIntMul c c') (evalMonAt_mMul R env 0 m m'))
              (R.symm (SetoidRing.mid4 R (R.ofInt c) (evalMon R env m)
                (R.ofInt c') (evalMon R env m')))
          refine R.trans (R.congrAdd h1 ih) ?_
          exact R.symm (R.leftDistrib (R.mul (R.ofInt c) (evalMon R env m))
            (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env rest))

theorem evalPoly_pNeg {α : Type} (R : SetoidRing α) (env : Nat → α) :
    ∀ p : Poly, R.eq (evalPoly R env (pNeg p)) (R.neg (evalPoly R env p)) := by
  intro p
  induction p with
  | nil => exact R.symm (SetoidRing.negZero R)
  | cons t rest ih =>
      cases t with
      | mk c' m' =>
          show R.eq (R.add (R.mul (R.ofInt (-c')) (evalMon R env m'))
            (evalPoly R env (pNeg rest)))
            (R.neg (R.add (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env rest)))
          refine R.trans (R.congrAdd (R.trans
            (R.congrMul (R.ofIntNeg c') (R.refl (evalMon R env m')))
            (SetoidRing.negMulL R (R.ofInt c') (evalMon R env m'))) ih) ?_
          exact R.symm (SetoidRing.negAdd R (R.mul (R.ofInt c') (evalMon R env m'))
            (evalPoly R env rest))

theorem evalPoly_pMul {α : Type} (R : SetoidRing α) (env : Nat → α) (p acc : Poly) :
    ∀ q : Poly, R.eq (evalPoly R env (q.foldl (fun a x => pAdd a (mScale x.1 x.2 p)) acc))
      (R.add (evalPoly R env acc) (R.mul (evalPoly R env p) (evalPoly R env q))) := by
  intro q
  induction q generalizing acc with
  | nil =>
      exact R.trans (R.symm (R.addZero (evalPoly R env acc)))
        (R.congrAdd (R.refl (evalPoly R env acc)) (R.symm (R.mulZero (evalPoly R env p))))
  | cons t rest ih =>
      cases t with
      | mk c' m' =>
          show R.eq (evalPoly R env
            (rest.foldl (fun a x => pAdd a (mScale x.1 x.2 p)) (pAdd acc (mScale c' m' p))))
            (R.add (evalPoly R env acc)
              (R.mul (evalPoly R env p)
                (R.add (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env rest))))
          have hp : R.eq (evalPoly R env (pAdd acc (mScale c' m' p)))
              (R.add (evalPoly R env acc)
                (R.mul (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env p))) :=
            R.trans (evalPoly_fold_pIns R env acc (mScale c' m' p))
              (R.congrAdd (R.refl _) (evalPoly_mScale R env c' m' p))
          refine R.trans (R.trans (ih (pAdd acc (mScale c' m' p)))
            (R.congrAdd hp (R.refl _))) ?_
          refine R.trans (R.addAssoc _ _ _) ?_
          refine R.trans (R.congrAdd (R.refl _)
            (R.congrAdd (R.symm (R.mulComm (evalPoly R env p)
              (R.mul (R.ofInt c') (evalMon R env m')))) (R.refl _))) ?_
          exact R.congrAdd (R.refl _) (R.symm (R.leftDistrib (evalPoly R env p)
            (R.mul (R.ofInt c') (evalMon R env m')) (evalPoly R env rest)))


/-! ## The soundness theorem -/

theorem evalR_norm {α : Type} (R : SetoidRing α) (env : Nat → α) :
    ∀ e : RExpr, R.eq (evalR R env e) (evalPoly R env (normR e))
  | RExpr.const k => by
      show R.eq (R.ofInt k) (evalPoly R env (if k = 0 then ([] : Poly) else [(k, [])]))
      split
      next hk =>
        subst hk
        exact R.ofIntZero
      next hk =>
        show R.eq (R.ofInt k) (R.add (R.mul (R.ofInt k) (evalMon R env [])) R.zero)
        exact R.trans (R.symm (R.mulOne (R.ofInt k)))
          (R.symm (R.addZero (R.mul (R.ofInt k) (evalMon R env []))))
  | RExpr.var i => by
      show R.eq (env i) (evalPoly R env [(1, List.replicate i 0 ++ [1])])
      show R.eq (env i)
        (R.add (R.mul (R.ofInt 1) (evalMon R env (List.replicate i 0 ++ [1]))) R.zero)
      have hv : R.eq (evalMonAt R env 0 (List.replicate i 0 ++ [1])) (env i) := by
        have h0 := evalMonAt_var R env i 0
        simpa only [Nat.zero_add] using h0
      have hm : R.eq (R.mul (R.ofInt 1) (evalMon R env (List.replicate i 0 ++ [1]))) (env i) :=
        R.trans (R.congrMul R.ofIntOne (R.refl _))
          (R.trans (SetoidRing.mulOneL R (evalMonAt R env 0 (List.replicate i 0 ++ [1]))) hv)
      exact R.trans (R.symm hm)
        (R.symm (R.addZero (R.mul (R.ofInt 1) (evalMon R env (List.replicate i 0 ++ [1])))))
  | RExpr.add a b =>
      R.trans (R.congrAdd (evalR_norm R env a) (evalR_norm R env b))
        (R.symm (evalPoly_fold_pIns R env (normR a) (normR b)))
  | RExpr.neg a =>
      R.trans (R.congrNeg (evalR_norm R env a))
        (R.symm (evalPoly_pNeg R env (normR a)))
  | RExpr.mul a b =>
      R.trans (R.congrMul (evalR_norm R env a) (evalR_norm R env b))
        (R.trans
          (R.symm (SetoidRing.zeroAdd R
            (R.mul (evalPoly R env (normR a)) (evalPoly R env (normR b)))))
          (R.symm (evalPoly_pMul R env (normR a) [] (normR b))))
  | RExpr.sub a b =>
      R.trans (R.subDef (evalR R env a) (evalR R env b))
        (R.trans (R.congrAdd (evalR_norm R env a) (R.congrNeg (evalR_norm R env b)))
          (R.trans (R.congrAdd (R.refl _) (R.symm (evalPoly_pNeg R env (normR b))))
            (R.symm (evalPoly_fold_pIns R env (normR a) (pNeg (normR b))))))

/-- Two expressions with the same normal form have equal values. -/
theorem ring_eq {α : Type} (R : SetoidRing α) (env : Nat → α) (e1 e2 : RExpr)
    (h : normR e1 = normR e2) : R.eq (evalR R env e1) (evalR R env e2) := by
  have h1 := evalR_norm R env e1
  rw [h] at h1
  exact R.trans h1 (R.symm (evalR_norm R env e2))

/-! ## The two instances -/

/-- The rational shares as a commutative ring. -/
def ratRing : SetoidRing RatV3 where
  eq := qEq
  refl := fun a => qEq_refl a
  symm := fun h => qEq_symm h
  trans := fun h1 h2 => qEq_trans h1 h2
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  sub := qSub
  mul := qMul
  ofInt := qOfInt
  congrAdd := fun h1 h2 => qEq_congr_add h1 h2
  congrNeg := fun h => qEq_congr_neg h
  congrMul := fun h1 h2 => qEq_congr_mul h1 h2
  subDef := fun a b => qEq_refl (qAdd a (qNeg b))
  ofIntZero := qEq_refl qZero
  ofIntOne := qEq_refl qOne
  ofIntAdd := fun a b => by
    show qEq (qOfInt (a + b)) (qAdd (qOfInt a) (qOfInt b))
    simp only [qEq, qOfInt, qAdd, Int.natCast_mul, Int.natCast_one] <;> omega
  ofIntMul := fun a b => by
    show qEq (qOfInt (a * b)) (qMul (qOfInt a) (qOfInt b))
    simp only [qEq, qOfInt, qMul, Int.natCast_mul, Int.natCast_one] <;> omega
  ofIntNeg := fun a => by
    show qEq (qOfInt (-a)) (qNeg (qOfInt a))
    simp only [qEq, qOfInt, qNeg] <;> omega
  addComm := fun a b => qAdd_comm a b
  addAssoc := fun a b c => qAdd_assoc a b c
  addZero := fun a => qAdd_zero a
  addNeg := fun a => qAdd_neg a
  mulComm := fun a b => qMul_comm a b
  mulAssoc := fun a b c => qMul_assoc a b c
  mulOne := fun a => qMul_one a
  mulZero := fun a => qMul_zero a
  leftDistrib := fun a b c => qMul_distrib a b c

/-- The sum of two embedded shares is the embedding of their sum. -/
theorem gadd_ofRat (a b : RatV3) :
    gEq (gAdd (gOfRat a) (gOfRat b)) (gOfRat (qAdd a b)) :=
  ⟨qEq_refl _, qEq_trans (qAdd_comm qZero qZero) (qAdd_zero qZero)⟩

/-- The negation of an embedded share is the embedding of its negation. -/
theorem gneg_ofRat (a : RatV3) : gEq (gNeg (gOfRat a)) (gOfRat (qNeg a)) :=
  ⟨qEq_refl _, bt2_qNeg_zero⟩

/-- The Gaussian shares as a commutative ring. -/
def gaussRing : SetoidRing GaussianRat where
  eq := gEq
  refl := fun a => bt3_gEq_refl a
  symm := fun h => bt3_gEq_symm h
  trans := fun h1 h2 => bt3_gEq_trans h1 h2
  zero := gZero
  one := gOne
  add := gAdd
  neg := gNeg
  sub := gSub
  mul := gMul
  ofInt := fun k => gOfRat (qOfInt k)
  congrAdd := fun h1 h2 => bt3_gAdd_congr h1 h2
  congrNeg := fun h => bt3_gNeg_congr h
  congrMul := fun h1 h2 => bt3_gMul_congr h1 h2
  subDef := fun a b => bt3_gEq_refl (gAdd a (gNeg b))
  ofIntZero := bt3_gEq_refl gZero
  ofIntOne := bt3_gEq_refl gOne
  ofIntAdd := fun a b =>
    bt3_gEq_trans (QB2.qb2_gOfRat_congr (ratRing.ofIntAdd a b))
      (bt3_gEq_symm (gadd_ofRat (qOfInt a) (qOfInt b)))
  ofIntMul := fun a b =>
    bt3_gEq_trans (QB2.qb2_gOfRat_congr (ratRing.ofIntMul a b))
      (bt3_gEq_symm (QB2.qb2_gMul_gOfRat (qOfInt a) (qOfInt b)))
  ofIntNeg := fun a =>
    bt3_gEq_trans (QB2.qb2_gOfRat_congr (ratRing.ofIntNeg a))
      (bt3_gEq_symm (gneg_ofRat (qOfInt a)))
  addComm := fun a b => bt3_gAdd_comm_l a b
  addAssoc := fun a b c => bt3_gAdd_assoc_l a b c
  addZero := fun a => bt3_gAdd_zero_r a
  addNeg := fun a => ⟨qAdd_neg a.1, qAdd_neg a.2⟩
  mulComm := fun a b => bt3_gMul_comm_l a b
  mulAssoc := fun a b c => bt3_gMul_assoc_l a b c
  mulOne := fun a => bt3_gMul_one_r a
  mulZero := fun a => bt3_gMul_zero_r a
  leftDistrib := fun a b c => bt3_gMul_distrib_l a b c

/-- Reflection on the rational shares. -/
theorem qRing_eq (env : Nat → RatV3) (e1 e2 : RExpr) (h : normR e1 = normR e2) :
    qEq (evalR ratRing env e1) (evalR ratRing env e2) :=
  ring_eq ratRing env e1 e2 h

/-- Reflection on the Gaussian shares. -/
theorem gRing_eq (env : Nat → GaussianRat) (e1 e2 : RExpr) (h : normR e1 = normR e2) :
    gEq (evalR gaussRing env e1) (evalR gaussRing env e2) := by
  show gEq (evalR gaussRing env e1) (evalR gaussRing env e2)
  exact ring_eq gaussRing env e1 e2 h


/-! ## Sanity checks of the reflection -/

example : normR (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
    (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
    = normR (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0))
      (RExpr.mul (RExpr.var 1) (RExpr.var 1))) := rfl

example : normR (RExpr.add (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 2))
    = normR (RExpr.add (RExpr.var 0) (RExpr.add (RExpr.var 1) (RExpr.var 2))) := rfl

example : normR (RExpr.neg (RExpr.add (RExpr.var 0) (RExpr.var 1)))
    = normR (RExpr.add (RExpr.neg (RExpr.var 0)) (RExpr.neg (RExpr.var 1))) := rfl

example : normR (RExpr.sub (RExpr.add (RExpr.var 0) (RExpr.var 1)) (RExpr.var 1))
    = normR (RExpr.var 0) := rfl

/-- The rational reflection closes a two-variable identity. -/
theorem ringKit_test_q (u v : RatV3) :
    qEq (qMul (qAdd u v) (qSub u v)) (qSub (qMul u u) (qMul v v)) :=
  qRing_eq (fun i => if i = 0 then u else v)
    (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
      (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
    (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0))
      (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl

/-- The Gaussian reflection closes the same identity. -/
theorem ringKit_test_g (u v : GaussianRat) :
    gEq (gMul (gAdd u v) (gSub u v)) (gSub (gMul u u) (gMul v v)) :=
  gRing_eq (fun i => if i = 0 then u else v)
    (RExpr.mul (RExpr.add (RExpr.var 0) (RExpr.var 1))
      (RExpr.sub (RExpr.var 0) (RExpr.var 1)))
    (RExpr.sub (RExpr.mul (RExpr.var 0) (RExpr.var 0))
      (RExpr.mul (RExpr.var 1) (RExpr.var 1))) rfl


/-! ## The three-by-three determinant expressions -/

/-- The determinant of an explicit nine-entry matrix, as a ring expression. -/
def detE (a b c d e f g h i : RExpr) : RExpr :=
  RExpr.add
    (RExpr.mul a (RExpr.sub (RExpr.mul e i) (RExpr.mul f h)))
    (RExpr.add
      (RExpr.neg (RExpr.mul b (RExpr.sub (RExpr.mul d i) (RExpr.mul f g))))
      (RExpr.mul c (RExpr.sub (RExpr.mul d h) (RExpr.mul e g))))

/-- The determinant of a three-by-three matrix of variables read from a base index. -/
def detV (k : Nat) : RExpr :=
  detE (RExpr.var k) (RExpr.var (k + 1)) (RExpr.var (k + 2))
    (RExpr.var (k + 3)) (RExpr.var (k + 4)) (RExpr.var (k + 5))
    (RExpr.var (k + 6)) (RExpr.var (k + 7)) (RExpr.var (k + 8))

/-- One entry of the product of two variable matrices: nine variables each. -/
def mulEntryE (i j : Nat) : RExpr :=
  RExpr.add (RExpr.mul (RExpr.var (3 * i)) (RExpr.var (9 + j)))
    (RExpr.add (RExpr.mul (RExpr.var (3 * i + 1)) (RExpr.var (12 + j)))
      (RExpr.add (RExpr.mul (RExpr.var (3 * i + 2)) (RExpr.var (15 + j)))
        (RExpr.const 0)))

/-- The determinant of the product of two variable matrices. -/
def detMulE : RExpr :=
  detE (mulEntryE 0 0) (mulEntryE 0 1) (mulEntryE 0 2)
    (mulEntryE 1 0) (mulEntryE 1 1) (mulEntryE 1 2)
    (mulEntryE 2 0) (mulEntryE 2 1) (mulEntryE 2 2)

/-- The product of the two determinants. -/
def detProdE : RExpr := RExpr.mul (detV 0) (detV 9)

-- Determinant multiplicativity in three dimensions, by reflection.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem detMul_norm : normR detMulE = normR detProdE := rfl

end RingKit

end Qubiticks
