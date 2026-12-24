import PlanarHgas.MajorityLayer
import PlanarHgas.BooleanApprox

/-!
# Majority has no constant-depth polynomial-size Boolean circuits

The approximation and the obstruction are both over the field with
two elements. We choose the input length after fixing the polynomial
size bound and the depth of the proposed family.
-/
namespace PlanarHgas.Circuits.Lower
open Finset FixedField BitWords Polynomial
noncomputable section

private theorem count {n : ℕ} (a : Fin n → Bool) :
    (List.ofFn a).count true = ∑ i, if a i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    cases a 0 <;> simp [add_comm]

theorem word_count {n : ℕ} (x : Cube n) : (word x).count true = x.card := by
  have he : univ.filter (fun i => i ∈ x) = x := by ext; simp
  rw [word,count]
  simp only [decide_eq_true_eq]
  rw [← sum_filter,he]
  simp

theorem agrees {n : ℕ} (hn : 0 < n) (f : ∀ m, Circuit Empty m)
    (h : ∀ w : Word, eval Empty.elim w (f w.length) = true ↔ majority w)
    (x : Cube n) : bit (out (f n) x) = maj x := by
  have he (m) (hm : (word x).length = m) :
      eval Empty.elim (word x) (f m) = true ↔ majority (word x) := by
    subst m
    exact h _
  have ht := he n (length_word x)
  simp only [majority,length_word,word_count,hn,true_and] at ht
  simp only [bit,out,maj,ht]

theorem majority_lower : ¬ AC0 majority := by
  intro hc
  have hh : Computes (Empty.elim : Empty → Language) majority := by
    unfold AC0 at hc
    convert hc using 1
  obtain ⟨_,q,d,f,hf,he⟩ := hh.size
  let S : ℕ[X] := X^d+1
  let N : ℕ[X] := C 2 * (C 4*S*S+S)
  obtain ⟨r,hr,hsmall⟩ := exp_dominates ((q.comp N)*(N+1)*C 2)
  let s := r^d+1
  let k := 4*s*s
  let n := 2*(k+s)
  have hn : 0 < n := by unfold n k s; positivity
  have hsize : q.eval n * (n+1) * 2 < 2^r := by
    simpa only [eval_mul,eval_comp,eval_add,eval_C,eval_one,N,S,eval_pow,eval_X]
      using hsmall
  obtain ⟨p,t,hp,hb,ht⟩ := approximate (hf n).1 hr
  have hdist : n.choose k ≤ t.card :=
    distance hp (by unfold n s; omega) t (fun x hx =>
      (ht x hx).trans (agrees hn f he x))
  have hmid : 2^n ≤ (n+1)*2*n.choose k :=
    layer_bound (s := s) rfl le_rfl (Nat.succ_pos _)
  have hle : 2^r * n.choose k ≤ q.eval n * (n+1) * 2 * n.choose k := by
    calc
      _ ≤ nodes (f n) * 2^n := (Nat.mul_le_mul_left _ hdist).trans hb
      _ ≤ q.eval n * ((n+1)*2*n.choose k) := Nat.mul_le_mul (hf n).2 hmid
      _ = _ := by ring
  exact (Nat.mul_lt_mul_of_pos_right hsize
    (Nat.choose_pos (by unfold n; omega : k ≤ n))).not_ge hle

end
end PlanarHgas.Circuits.Lower
