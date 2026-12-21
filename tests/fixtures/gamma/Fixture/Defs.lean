/- The edited module of tests/checks/test_gamma.py: each theorem exercises one rule of the exact comparison. -/
namespace Fixture

def P (n : Nat) : Prop := n = n

namespace Alt
def P (m : Nat) : Prop := m = m
end Alt

def Q (n : Nat) : Bool := match n with | 0 => true | _ => false

class C (α : Type) where
  val : Nat

instance instA : C Nat := ⟨1⟩

class D (α : Type) where
  val : Nat

-- Auto-named: Lean names it `instDNat`.
instance : D Nat := ⟨3⟩
-- User-named, with the very name Lean would give it.
instance instDInt : D Int := ⟨3⟩
-- Auto-named (`instDBool`), its declaration range starting at the doc comment (#273).
/-- Documented. -/ noncomputable instance : D Bool := ⟨3⟩
-- User-named, written as wide as the `instance` keyword: `«instDS»` takes 8 columns.
@[reducible] instance «instDS» : D String := ⟨3⟩

def helper : True := trivial

def W (n : Nat) : Nat := n + 1
-- `rw` realizes an equation lemma of `W` on demand, in this module (#313).
theorem viaEq (n : Nat) : W n = W n := by rw [W]

-- `aux` never names `s`, but its tactic asks whether `s` is `1`: its value follows `s` (#293).
def s : Nat := 0
def aux : Nat := by
  first
  | fail_if_success change (if s = 1 then Nat else Bool)
    exact Nat.zero
  | exact Nat.succ Nat.zero
theorem retained : s = aux := rfl
-- `aux` behind an alias.
def viaAux : Nat := aux
theorem aliased : viaAux = viaAux := rfl
-- A wrapper that names `t`: the same whatever `t`'s value.
def t : Nat := 0
def wrapT : Nat := t
theorem wrapped : wrapT = t := rfl
-- Follows `t` as `aux` follows `s`, but no theorem reaches it.
def unrelated : Nat := by
  first
  | fail_if_success change (if t = 1 then Nat else Bool)
    exact Nat.zero
  | exact Nat.succ Nat.zero

theorem usesP (n : Nat) : P n → P n := id
theorem similar (n : Nat) : P n → P n := id
theorem binder {n : Nat} : n = n := rfl
theorem renamed (n : Nat) : n + 0 = n := rfl
theorem univ.{u} (α : Sort u) (a : α) : a = a := rfl
theorem shared : (∀ {n : Nat}, n = n) ∧ (∀ (n : Nat), n = n) := ⟨rfl, fun _ => rfl⟩
theorem viaInstance : C.val Nat = C.val Nat := rfl
theorem viaAuto : D.val Nat = D.val Nat := rfl
theorem viaNamed : D.val Int = D.val Int := rfl
theorem viaModified : D.val Bool = D.val Bool := rfl
theorem viaQuoted : D.val String = D.val String := rfl
theorem withMatch (n : Nat) : (match n with | 0 => true | _ => false) = (match n with | 0 => true | _ => false) := rfl
theorem gone : True := helper

end Fixture
