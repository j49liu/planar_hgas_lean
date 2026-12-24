import PlanarHgas.StackCompile
import PlanarHgas.StackRat

/-! Compilation of typed data operations, including conversions between
framed lists of bits and bare binary machine input. -/
namespace PlanarHgas.BitModel
open Stack BitWords Width

variable {A B : Type} [Width A] [Width B]

theorem code_stream (l : List A) : code l = stream code l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pair (code a) (code l) = _
    rw [ih,stream_cons]

theorem code_binary (w : Word) : code w = binary w := code_stream _

theorem code_append (l r : List A) : code (l++r) = code l ++ code r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change pair (code x) (code (l++r)) = pair (code x) (code l) ++ code r
    rw [ih,pair,pair,List.append_assoc]

theorem code_small {n : A → ℕ} (h : Small n bits) : Small n (fun a => (code a).length) := by
  obtain ⟨c,hc⟩ := Width.short (A := A)
  exact ((Small.const c).mul (h.add (.const 1))).mono hc

private theorem view_computes :
    Computes (fun l : List A => code l) (fun l => code (uncons l)) := by
  have hi := Computes.id (u := fun l : List A => code l)
  apply (hi.isEmpty.cond (.const []) ((Computes.const [true]).append hi)).congr
  intro l
  cases l with
  | nil => rfl
  | cons x l =>
    change (if (pair (code x) (code l)).isEmpty then [] else _) = _
    have hn : (pair (code x) (code l)).isEmpty = false := by
      obtain ⟨_,_,he⟩ := Cmd.nonempty_pair (code x) (code l)
      rw [he]
      rfl
    rw [hn]
    rfl

private theorem incl_computes : Computes int (fun z => rat (z:ℚ)) := by
  apply (Computes.id.pair (.const (1:ℕ).bits)).congr
  simp [rat]

theorem Primitive.build {f : A → B} (hf : Primitive f) :
    Build (fun a => (code a).length) code (fun a => code (f a)) := by
  cases hf with
  | id => exact .id .id
  | literal b => exact .const .id (code b)
  | fst => exact Computes.id.fst.build
  | snd => exact Computes.id.snd.build
  | some => exact (Build.const .id [true]).append (.id .id)
  | view => exact view_computes.build
  | @cons X _ =>
    apply Build.congr (Build.id .id)
    rintro ⟨x,l⟩
    rfl
  | @append X _ =>
    have h := Computes.id (u := fun t : List X × List X => pair (code t.1) (code t.2))
    exact (h.fst.append h.snd).build.congr (fun t => (code_append t.1 t.2).symm)
  | neg => exact (Computes.id (u := fun b => [b])).unaryBool (!·) |>.build
  | number =>
    rw [show (code : Word → Word) = binary from funext code_binary]
    have h := (Build.id (u := binary) .id).unbinary (v := fun w => w)
    exact h.trans (Stack.number.build.param h.output)
  | digits =>
    simp only [code_binary]
    exact Stack.digits.build.binary
  | int => exact intOf.build
  | sign => exact Stack.sign.build
  | abs => exact Stack.natAbs.build
  | incl => exact incl_computes.build
  | num => exact (Computes.id (u := fun q => rat q)).fst.build
  | den => exact (Computes.id (u := fun q => rat q)).snd.build
  | iadd => exact Stack.iadd.build
  | isub => exact Stack.isub.build
  | imul => exact Stack.imul.build
  | idiv => exact Stack.idiv.build
  | ilt => exact Stack.ilt.build
  | qadd => exact Stack.qadd.build
  | qmul => exact Stack.qmul.build
  | qdiv => exact Stack.qdiv.build
  | qlt => exact Stack.qlt.build

end PlanarHgas.BitModel
