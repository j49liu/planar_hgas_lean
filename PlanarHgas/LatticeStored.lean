import PlanarHgas.LatticeLoop

/-!
# Materializing coordinates during lattice reduction

Projecting one row requires a dot product. Storing the whole projected
row before the next recursive call avoids repeating that dot product for
every coordinate of every later projection. We prove equality with the
function-valued implementation, including equality on dependent rows.
-/

namespace PlanarHgas.Lattice.Stored
variable {m : ℕ}

@[simp] theorem lookup {α : Type} (v : Fin m → α) : (Vector.ofFn v).get = v := by
  funext i
  change (Vector.ofFn v)[i.val] = _
  simp

def project (x y : Vec m) : Vector ℚ m :=
  let q := mu x y
  Vector.ofFn (fun i => y i - q * x i)

@[simp] theorem project_get (x y : Vec m) : (project x y).get = proj x y := by
  funext i
  simp [project,proj]

def projectRows (x : Vec m) (xs : List (Vec m)) : List (Vec m) :=
  (xs.map (project x)).map Vector.get

@[simp] theorem projectRows_eq (x : Vec m) (xs : List (Vec m)) :
    projectRows x xs = xs.map (proj x) := by simp [projectRows, Function.comp_def]

def remainder : List (Vec m) → Vec m → Vector ℚ m
  | [],v => Vector.ofFn v
  | x::xs,v => remainder (projectRows x xs) (project x v).get
termination_by xs _ => xs.length
decreasing_by simp

@[simp] theorem remainder_get (xs : List (Vec m)) (v : Vec m) :
    (remainder xs v).get = residual xs v := by
  induction xs using gram.induct generalizing v with
  | case1 => funext i; simp [remainder]
  | case2 x xs ih =>
    simp at ih
    rw [remainder,projectRows_eq,project_get,ih,residual_cons]

def coefficients : List (Vec m) → Vec m → List ℤ
  | [],_ => []
  | x::xs,v =>
    let ks := coefficients (projectRows x xs) (project x v).get
    round (mu x (v - combine ks xs)) :: ks
termination_by xs _ => xs.length
decreasing_by simp

@[simp] theorem coefficients_eq (xs : List (Vec m)) (v : Vec m) :
    coefficients xs v = coeffs xs v := by
  induction xs using gram.induct generalizing v with
  | case1 => rw [coefficients,coeffs]
  | case2 x xs ih =>
    simp at ih
    rw [coefficients,projectRows_eq,project_get,ih,coeffs]

def test (p : List (Vec m)) (x y : Vec m) : Bool :=
  let u := remainder p x
  let v := remainder p y
  decide (2 * sqLen (project u.get v.get).get < sqLen u.get)

@[simp] theorem test_eq (p : List (Vec m)) (x y : Vec m) : test p x y = dropTest p x y := by
  simp [test,dropTest]

def findDrop (p : List (Vec m)) :
    List (Vec m) → Option (List (Vec m) × Vec m × Vec m × List (Vec m))
  | x :: y :: t =>
    if test p x y then some (p,x,y,t) else findDrop (p ++ [x]) (y::t)
  | _ => none

@[simp] theorem findDrop_eq (p xs : List (Vec m)) : findDrop p xs = seek p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y t => rw [findDrop,seek,test_eq,ih]

def exchange (p : List (Vec m)) (x y : Vec m) : Vector ℚ m :=
  let xs := p ++ [x]
  let ks := coefficients xs y
  Vector.ofFn (y - combine ks xs)

@[simp] theorem exchange_get (p : List (Vec m)) (x y : Vec m) :
    (exchange p x y).get = replace p x y := by
  funext i
  simp [exchange, replace, shorten]

def advance (xs : List (Vec m)) : Option (List (Vec m)) :=
  match findDrop [] xs with
  | none => none
  | some (p,x,y,t) => some (p ++ (exchange p x y).get :: x :: t)

@[simp] theorem advance_eq (xs : List (Vec m)) : advance xs = step xs := by
  unfold advance step
  rw [findDrop_eq]
  cases seek [] xs <;> simp

def loop : ℕ → List (Vec m) → List (Vec m)
  | 0,xs => xs
  | k+1,xs => match advance xs with
    | none => xs
    | some ys => loop k ys

@[simp] theorem loop_eq (k : ℕ) (xs : List (Vec m)) : loop k xs = run k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [loop,run,advance_eq]
    cases step xs <;> simp [ih]

def first (xs : List (Vec m)) (b : ℕ) : Vector ℚ m :=
  Vector.ofFn ((loop (budget xs.length b) xs).headD 0)

@[simp] theorem first_get (xs : List (Vec m)) (b : ℕ) :
    (first xs b).get = short xs b := by
  funext i
  simp [first,short]

end PlanarHgas.Lattice.Stored
