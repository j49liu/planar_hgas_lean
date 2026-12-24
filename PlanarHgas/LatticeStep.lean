import PlanarHgas.LatticeSeek
import PlanarHgas.LatticeShorten
import PlanarHgas.LatticeGram

/-! One size reduction followed by an adjacent exchange. -/
namespace PlanarHgas.Lattice
variable {m : ℕ}

theorem residual_shorten (p t : List (Vec m)) (y : Vec m) :
    residual p (shorten (p ++ t) y) =
      shorten (t.map (residual p)) (residual p y) := by
  induction p using gram.induct generalizing t y with
  | case1 => simp [show residual ([] : List (Vec m)) = id from funext residual_nil]
  | case2 x xs ih =>
    have he : residual (x::xs) = residual (xs.map (proj x)) ∘ proj x :=
      funext (residual_cons x xs)
    rw [List.cons_append,residual_cons,proj_shorten,List.map_append,he,Function.comp_apply,
      ← List.map_map]
    simpa using ih (t.map (proj x)) (proj x y)

theorem gram_shorten (p t : List (Vec m)) (y : Vec m) :
    gram (p ++ shorten p y :: t) = gram (p ++ y :: t) := by
  have he : residual p (shorten p y) = residual p y := by
    simpa using residual_shorten p [] y
  rw [gram_append,gram_append p (y :: t),List.map_cons,List.map_cons,he]

def replace (p : List (Vec m)) (x y : Vec m) := shorten (p ++ [x]) y

theorem gram_replace (p t : List (Vec m)) (x y : Vec m) :
    gram (p ++ replace p x y :: x :: t) = gram (p ++ x :: y :: t) := by
  have he : gram (p ++ x :: replace p x y :: t) = gram (p ++ x :: y :: t) := by
    simpa [replace] using gram_shorten (p ++ [x]) t y
  rw [← he,gram_append,gram_append p (x :: _)]
  simp only [List.map_cons]
  rw [gram_exchange]

theorem gram_decrease {p : List (Vec m)} {x y : Vec m} (hd : dropTest p x y = true) :
    gram (p ++ [replace p x y]) ≤ 3/4 * gram (p ++ [x]) := by
  rw [dropTest,decide_eq_true_eq] at hd
  have hz := shorten_single (residual p x) (residual p y)
  have h : sqLen (residual p (replace p x y)) ≤ 3/4 * sqLen (residual p x) := by
    rw [replace,residual_shorten,List.map_singleton]
    linarith
  rw [gram_append,gram_append p [x]]
  simp only [List.map_singleton,gram_cons,List.map_nil,show gram ([] : List (Vec m)) = 1 by rw [gram],
    mul_one]
  rw [mul_left_comm (3/4 : ℚ)]
  exact mul_le_mul_of_nonneg_left h (gram_nonneg p)

end PlanarHgas.Lattice
