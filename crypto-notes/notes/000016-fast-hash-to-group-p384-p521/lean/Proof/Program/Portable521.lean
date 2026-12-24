import Spec.Portable
import Proof.Program.Portable
import Proof.Program.Words521
import Proof.Field.P521
import Proof.Field.InPlace
/-! # P-521: field/portable.c keeps its contracts -/
namespace HashToGroup.Program
open Standards HashToGroup.Code NistP Isa NistP.Word Isa.Word NistP.Shell NistP.Shell.P521
open Field Field.P521

theorem tighten521 {G : Calls} (I : Implements G Field.code) (x) (h : Cls 8 (sub x 0 9)) :
    B521.Is 1 (sub (G.fn Field.code.fastp521_fe_tighten_portable.id x) 0 9) (B521.fe Sp800186.P521.p (sub x 0 9)) := by
  rw [(I _ code.fastp521_fe_tighten_portable rfl x).1]
  exact (fe_tighten_ok _ x h).imp_right (gf_eq (by decide +kernel))

theorem library521 {B : Build} {F G : Calls} (I : Implements G Field.code) (T : Takes (W521.as521 B) F G portable521) :
    Library (W521.as521 B) F Sp800186.P521.p := by
  have e : C.p = Sp800186.P521.p := by decide +kernel
  have own : ∀ i {f}, Field.code[i]? = some (some f) → G.fn i = f.eval G := fun i _ b => funext fun x => (I _ _ b x).1
  have tight : FeToWords (G.fn code.fastp521_fe_to_words_portable.id) := own code.fastp521_fe_to_words_portable.id rfl ▸ fe_to_words_ok G
  simp only [Takes, portable521, List.forall_mem_cons] at T
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, -⟩ := T
  rw [own code.fastp521_fe_mul_portable.id rfl] at t1
  rw [own code.fastp521_fe_sqr_portable.id rfl] at t2
  rw [own code.fastp521_fe_add_portable.id rfl] at t3
  rw [own code.fastp521_fe_sub_portable.id rfl] at t4
  rw [own code.fastp521_fe_is_zero_portable.id rfl] at t5
  rw [own code.fastp521_fe_to_words_portable.id rfl] at t6
  rw [own code.fastp521_fe_from_words_portable.id rfl] at t7
  rw [own code.fastp521_words_from_bytes_portable.id rfl] at t8
  rw [own code.fastp521_words_to_bytes_portable.id rfl] at t9
  constructor <;> intro x <;>
    simp only [Nat.reduceEqDiff, ↓reduceIte, t1, t2, t3, t4, t5, t6, t7, t8, t9, Build.Is, Build.fe] <;> parts
  · exact fun a b => (fe_mul_ok G x a b).imp_right (gf_mul e)
  · exact fun a => (fe_sqr_ok G x a).imp_right (gf_sqr e)
  · exact fun _ _ a b c => (fe_add_ok G x _ _ a b c).imp_right (gf_add e)
  · exact fun _ a b c => (fe_sub_ok G x _ a b c).imp_right (gf_sub e)
  · exact fun a => mask_of (fe_is_zero_ok G tight x a) (gf_zero e)
  · exact fun a => have h := fe_to_words_ok G x a; isNum_of e h.1 (gf_eq e h.2)
  · rw [show Sec1.clog2 Sp800186.P521.p = 521 by decide +kernel]
    exact fun _ => (fe_from_words_ok G x).imp_right (congrArg _)
  · exact from_bytes_of (words_from_bytes_ok G x)
  · exact fun b hb k => to_bytes_of (words_to_bytes_ok G x _ (mask_top k)) b hb

end HashToGroup.Program
