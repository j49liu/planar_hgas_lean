import PlanarHgas.LatticeProj

/-! Projection and volume identities for adjacent basis exchanges. -/
namespace PlanarHgas.Lattice

variable {m : ℕ}

theorem gram_cons (x : Vec m) (xs : List (Vec m)) :
    gram (x::xs) = sqLen x * gram (xs.map (proj x)) := by rw [gram]

theorem proj_of_dot {x y : Vec m} (h : dot x y = 0) : proj x y = y := by simp [proj,mu,h]

theorem residual_append (xs ys : List (Vec m)) (z : Vec m) :
    residual (xs ++ ys) z = residual (ys.map (residual xs)) (residual xs z) := by
  induction xs using gram.induct generalizing ys z with
  | case1 =>
    rw [List.nil_append,residual_nil]
    simp [show residual ([] : List (Vec m)) = id from funext residual_nil]
  | case2 x xs ih =>
    have he : residual (x::xs) = residual (xs.map (proj x)) ∘ proj x :=
      funext (residual_cons x xs)
    rw [List.cons_append,residual_cons,List.map_append,he,Function.comp_apply,← List.map_map]
    simpa using ih (ys.map (proj x)) (proj x z)

theorem gram_append (xs ys : List (Vec m)) :
    gram (xs ++ ys) = gram xs * gram (ys.map (residual xs)) := by
  induction xs using gram.induct generalizing ys with
  | case1 =>
    simp [gram,show residual ([] : List (Vec m)) = id from funext residual_nil]
  | case2 x xs ih =>
    have he : residual (x::xs) = residual (xs.map (proj x)) ∘ proj x :=
      funext (residual_cons x xs)
    rw [List.cons_append,gram,List.map_append,gram_cons x xs,mul_assoc,he,← List.map_map]
    exact congrArg (sqLen x * ·) (by simpa using ih (ys.map (proj x)))

private theorem twice_dot (x y z : Vec m) :
    dot x (proj (proj x y) (proj x z)) = 0 ∧
      dot y (proj (proj x y) (proj x z)) = 0 := by
  have h : dot x (proj (proj x y) (proj x z)) = 0 := by
    rw [proj,dot_sub,dot_smul,dot_proj,dot_proj,mul_zero,sub_zero]
  refine ⟨h,?_⟩
  have hg := dot_proj (proj x y) (proj x z)
  change dot (y - mu x y • x) (proj (proj x y) (proj x z)) = 0 at hg
  rw [sub_dot,smul_dot,h,mul_zero,sub_zero] at hg
  exact hg

theorem proj_exchange (x y z : Vec m) :
    proj (proj x y) (proj x z) = proj (proj y x) (proj y z) := by
  let w := proj (proj x y) (proj x z)
  obtain ⟨hx,hy⟩ := twice_dot x y z
  have he : proj (proj y x) (proj y w) = w := by
    rw [proj_of_dot hy]
    apply proj_of_dot
    rw [proj,sub_dot,smul_dot,hx,hy,mul_zero,sub_zero]
  change w = _
  rw [← he]
  change proj (proj y x) (proj y (proj x z - mu (proj x y) (proj x z) • proj x y)) = _
  simp [show proj x y = y - mu x y • x from rfl,show proj x z = z - mu x z • x from rfl]

theorem sqLen_exchange (x y : Vec m) :
    sqLen x * sqLen (proj x y) = sqLen y * sqLen (proj y x) := by
  by_cases hx : x = 0
  · subst x; rw [proj_zero]; simp [sqLen,dot]
  by_cases hy : y = 0
  · subst y; rw [proj_zero]; simp [sqLen,dot]
  have hx' := mt sqLen_eq_zero.mp hx
  have hy' := mt sqLen_eq_zero.mp hy
  rw [proj_sq,proj_sq,mu,mu,dot_comm x y]
  field_simp

theorem gram_exchange (x y : Vec m) (xs : List (Vec m)) :
    gram (x :: y :: xs) = gram (y :: x :: xs) := by
  have h : proj (proj x y) ∘ proj x = proj (proj y x) ∘ proj y :=
    funext (proj_exchange x y)
  rw [gram,gram_cons y (x :: xs),List.map_cons,List.map_cons,gram_cons,gram_cons (proj y x) _,
    ← mul_assoc,← mul_assoc,sqLen_exchange,List.map_map,List.map_map,h]

end PlanarHgas.Lattice
