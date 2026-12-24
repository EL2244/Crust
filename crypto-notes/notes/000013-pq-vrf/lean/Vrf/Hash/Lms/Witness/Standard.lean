import Vrf.Hash.Lms.Main
/-! # Pins and controls: the scheme and the standard -/
namespace Vrf.Hash.Lms.Witness
open Common Standards.Rfc8554 LMOTS LMS
/-- The hash of one point, as Python's SHA-256 gives it, and the layout of a key and of a signature. -/
def Laid : Prop := let all {n} (b : Fin 256) : Str n := fun _ => b; let r := List.replicate (α := Fin 256)
  .ofFn (sha256 (.leaf (all 1) 2 (all 3) : Point 34 _ _)) = be 32 0x2695416d2a73a6f537045c2db84dca2fc9062c4dd57d905216674775f82d8d9b ∧
  ∃ t : Listed LMOTS_SHA256_N32_W8 LMS_SHA256_M32_H20, (t.shape true).h = 20 ∧
    @keyBytes LMOTS_SHA256_N32_W8 LMS_SHA256_M32_H20 (all 1) = [0, 0, 0, 8, 0, 0, 0, 4] ++ r 48 1 ∧
    @sigBytes LMOTS_SHA256_N32_W8 LMS_SHA256_M32_H20 t true 258 ([], all 1, fun _ => all 2, [all 3]) = [0, 0, 1, 2, 0, 0, 0, 4] ++ r 32 1 ++ r 1088 2 ++ [0, 0, 0, 8] ++ r 32 3
/-- The standard accepts each signature of the scheme. It refuses the signature with one more byte or with a node less. -/
def Accepts : Prop := ∀ [O : LMOTS.ParameterSet] [P : LMS.ParameterSet] (t : Listed O P) b k id (q : Fin (2 ^ P.h)) msg C hm,
  let pk := key (t.shape b) (M := Id) sha256 k id; let π := sign (t.shape b) (M := Id) sha256 k pk q msg C
  let v (S : Bytes) := LMS.verify Table1 Table2 (octets (keyBytes pk)) (octets S) (octets msg) hm
  v (sigBytes t b q π) = VALID ∧ (∀ x, v (sigBytes t b q π ++ [x]) = INVALID) ∧
    v (sigBytes t b q (π.1, π.2.1, π.2.2.1, π.2.2.2.tail)) = INVALID
/-- The standard refuses some proof of the right length. -/
def Differs : Prop := ∀ [O : LMOTS.ParameterSet] [P : LMS.ParameterSet] (t : Listed O P) b (q : Fin (2 ^ P.h)), ∃ pk π hm, π.2.2.2.length = P.h ∧
  LMS.verify Table1 Table2 (octets (keyBytes pk)) (octets (sigBytes t b q π)) (octets π.1) hm = INVALID

theorem laid : Laid := ⟨by decide +kernel, ⟨by simp [Table1], by simp [Table2]⟩, rfl, by decide +kernel, by decide +kernel⟩
theorem accepts : Accepts := fun t b k id q msg C hm => by
  have c := main.1.1 _ _ (t.shape b) sha256 k id q [] msg C
  have v := fun π => standard.2.1 t b (key (t.shape b) (M := Id) sha256 k id) q [] π
  dsimp only at c v ⊢
  generalize (sha256 : Point _ Bytes Bytes → Node) = g at c v ⊢
  have l := ((verify_some (t.shape b) g).1 c).1
  generalize hπ : sign (t.shape b) (M := Id) g k _ q msg C = π at c l ⊢
  obtain rfl : π.1 = msg := hπ ▸ rfl
  have h : 0 < LMS.h := by
    have v := t.2
    simp only [Table2, List.mem_cons, List.not_mem_nil, or_false] at v
    rcases v with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨(v π hm).1.trans (by rw [c]; rfl), fun x => Bool.eq_false_iff.2 fun a => ?_, (v (π.1, π.2.1, π.2.2.1, π.2.2.2.tail) hm).1.trans ?_⟩
  · have e := sig_length (t := t) b q π
    obtain ⟨O, P, t', a⟩ := standard.2.2.1 _ _ _ _ a
    obtain ⟨_, _, _, -, a, -⟩ := a b
    have := congrArg List.length (octets_inj a)
    rw [List.length_append, e, sig_length, List.length_singleton] at this
    omega
  · rw [verify, ite_eq_right (by rw [List.length_tail, l]; exact (Nat.sub_one_lt h.ne').ne)]; rfl
theorem differs : Differs := fun {O P} t b q => by
  let π : Proof (t.shape b) Bytes := ([], 0, fun _ => 0, .replicate P.h 0)
  have v := fun pk => (standard.2.1 t b pk q [] π (show 0 < limit by decide)).1
  dsimp only at v
  generalize (sha256 : Point _ Bytes Bytes → Node) = g at v
  let y := rootI (t.shape b) g 0 q (extractI (t.shape b) g 0 q π) π.2.2.2
  refine ⟨Fin.append (0 : Half) (y + 1), π, show 0 < limit by decide, List.length_replicate, (v _).trans (Bool.eq_false_iff.2 fun a => ?_)⟩
  obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a
  have := ((verify_some (t.shape b) g).1 a).2.1
  rw [Table.salt_append, Table.root_append] at this
  exact absurd (congrFun (left_eq_add.1 this) 0) (by decide)
theorem conforms : Laid ∧ Accepts ∧ Differs := ⟨laid, accepts, differs⟩
end Vrf.Hash.Lms.Witness
