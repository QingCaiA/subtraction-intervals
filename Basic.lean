import Std

namespace Band

/-- x = b-2a, y = c-b, z = 3a-c. -/
structure Params where
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  ha : a = x + y + z
  hb : b = 2*a + x
  hc : c = b + y

namespace Params

variable (w : Params)

/-- A possibly nonprimitive cycle length. -/
def span : Nat := if w.y ≤ w.z then w.a + w.b else w.b + w.c

def start : Nat := w.a + w.c

def head (n : Nat) : Nat :=
  if n < w.a then 0
  else if n < 2*w.a then 1
  else if n < w.b then 0
  else if n < 3*w.a then 2
  else if n < w.a+w.b then 1
  else 3

/-- One cycle, indexed from the first zero after the initial threes. -/
def cycle (i : Nat) : Nat :=
  if i < w.a-w.y then 0
  else if i < w.a then
    if w.a-w.y+w.x+w.z ≤ i then 4 else 2
  else if i < 2*w.a-w.y then 1
  else if i < w.b then 0
  else if i < w.b+w.z then 2
  else if i < w.a+w.b then 1
  else if i < w.a+w.b+(w.a-w.y) then 0
  else if i < 2*w.a+w.b then 2
  else if i < 3*w.a+w.b-w.y then 1
  else 3

def g (n : Nat) : Nat :=
  if n < w.start then w.head n
  else if 2*w.a+w.b+w.x ≤ n ∧ n < 2*w.a+w.c then 4
  else w.cycle ((n-w.start) % w.span)

theorem span_pos : 0 < w.span := by
  have := w.hx
  have := w.ha
  have := w.hb
  unfold span
  split <;> omega

theorem g_add_span (n : Nat) (hn : 2*w.a+w.c ≤ n) :
    w.g (n+w.span) = w.g n := by
  unfold g start
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show n+w.span-(w.a+w.c) = (n-(w.a+w.c))+w.span by omega, Nat.add_mod_right]

end Params
end Band
