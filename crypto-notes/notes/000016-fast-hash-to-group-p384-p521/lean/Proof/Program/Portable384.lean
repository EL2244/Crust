import Spec.Portable
import Proof.Program.Portable
import Proof.Program.Words384
import Proof.Field.P384
import Proof.Field.InPlace
/-! # P-384: field/portable.c keeps its contracts -/
namespace HashToGroup.Program
open Standards HashToGroup.Code NistP Isa NistP.Word Isa.Word NistP.Shell NistP.Shell.P384
open Field Field.P384

theorem library384 {B : Build} {F G : Calls} (I : Implements G Field.code) (T : Takes (W384.as384 B) F G portable384) :
    Library (W384.as384 B) F Sp800186.P384.p := by
  have e : C.p = Sp800186.P384.p := by decide +kernel
  have own : ∀ i {f}, Field.code[i]? = some (some f) → G.fn i = f.eval G := fun i _ b => funext fun x => (I _ _ b x).1
  have tight : FeTightenWords (G.fn code.fastp384_fe_tighten_portable.id) := own code.fastp384_fe_tighten_portable.id rfl ▸ fe_tighten_ok G
  simp only [Takes, portable384, List.forall_mem_cons] at T
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, -⟩ := T
  rw [own code.fastp384_fe_mul_portable.id rfl] at t1
  rw [own code.fastp384_fe_sqr_portable.id rfl] at t2
  rw [own code.fastp384_fe_add_portable.id rfl] at t3
  rw [own code.fastp384_fe_sub_portable.id rfl] at t4
  rw [own code.fastp384_fe_is_zero_portable.id rfl] at t5
  rw [own code.fastp384_fe_tighten_portable.id rfl] at t6
  rw [own code.fastp384_fe_from_words_portable.id rfl] at t7
  rw [own code.fastp384_words_from_bytes_portable.id rfl] at t8
  rw [own code.fastp384_words_to_bytes_portable.id rfl] at t9
  have any : ∀ a, Cls 8 a := fun _ h => absurd h (by decide)
  constructor <;> intro x <;> simp only [↓reduceIte, t1, t2, t3, t4, t5, t6, t7, t8, t9, Build.Is, Build.fe] <;> parts
  · exact fun _ _ => (fe_mul_ok G x (any _) (any _)).imp (e ▸ · le_rfl) (gf_mul e)
  · exact fun _ => (fe_sqr_ok G x (any _)).imp (e ▸ · le_rfl) (gf_sqr e)
  · exact fun _ _ a b _ => (fe_add_ok G x (fun _ => e ▸ a) fun _ => e ▸ b).imp (e ▸ · le_rfl) (gf_add e)
  · exact fun _ a b _ => (fe_sub_ok G x (fun _ => e ▸ a) fun _ => e ▸ b).imp (e ▸ · le_rfl) (gf_sub e)
  · exact fun _ => mask_of (fe_is_zero_ok G tight x (any _)) (gf_zero e)
  · exact fun _ => have h := fe_tighten_ok G x (any _); isNum_of e h.2.2.1 (gf_eq e h.2.2.2)
  · intro a
    rw [Nat.mod_eq_of_lt (a.trans_le (Sec1.le_two_pow_clog2 _))]
    exact ((fe_from_words_ok G x).2 (e ▸ a)).imp (e ▸ ·) (gf_eq e)
  · exact from_bytes_of (words_from_bytes_ok G x)
  · exact fun b hb k => to_bytes_of (words_to_bytes_ok G x _ (mask_top k)) b hb

end HashToGroup.Program
