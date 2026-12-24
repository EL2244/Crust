import Theorems.Rfc8554.Checksum
import Theorems.Rfc8554.Verification

/-! The tables and the formats of the inputs to `H`. -/
namespace Standards.Rfc8554
open LMOTS (n p w Table1)
open LMS (m h Table2)

/-- The column sig_len of Table 1. -/
theorem sig_len : Table1.map (fun P => 4 + P.n * (P.p + 1)) = [8516, 4292, 2180, 1124] := by decide

theorem Table6 : Table1.map (fun P =>
      (P.n, P.w, @LMOTS.B.u P.n P.w P.positive, @LMOTS.B.v P.n P.w P.positive, P.ls, P.p)) =
    [(32, 1, 256, 9, 7, 265), (32, 2, 128, 5, 6, 133), (32, 4, 64, 3, 4, 67), (32, 8, 32, 2, 0, 34)] := by decide

theorem find?_of_nodup {α : Type} {table : List α} (type : α → Typecode) (h : (table.map type).Nodup) {P : α}
    (hP : P ∈ table) : table.find? (type · = type P) = some P := by
  induction table with
  | nil => simp at hP
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at h hP
    rw [List.find?_cons]
    rcases hP with rfl | hP
    · simp
    · rw [decide_eq_false fun e => h.1 ⟨P, hP, e.symm⟩]; exact ih h.2 hP

/-- Each row is found by its typecode, and the two registries have no typecode in common (8). -/
theorem registered {P O} (hP : P ∈ Table2) (hO : O ∈ Table1) : HSS.Level.Registered Table1 Table2 ⟨P, O⟩ :=
  ⟨find?_of_nodup (·.type) (by decide) hO, find?_of_nodup (·.type) (by decide) hP⟩

theorem disjoint : (Table1.map (·.type) ++ Table2.map (·.type)).Nodup := by decide

/-- The size of a signature, by `HSS.length_sign`, if all levels have the LM-OTS parameter set `O`. -/
def SigSize (O : LMOTS.ParameterSet) (top : LMS.ParameterSet) (lower : List LMS.ParameterSet) : Nat :=
  HSS.SigSize ⟨top, O⟩ (lower.map (⟨·, O⟩))

open LMS in
/-- The column SigSize of Table 3, as erratum 7409 corrects it. -/
theorem Table3 : let (H10, H15, H20, H25) :=
      (LMS_SHA256_M32_H10, LMS_SHA256_M32_H15, LMS_SHA256_M32_H20, LMS_SHA256_M32_H25)
    [(H15, []), (H20, []), (H25, []), (H15, [H10]), (H15, [H15]), (H20, [H10]), (H20, [H15]), (H25, [H10]),
      (H25, [H15])].map (fun (top, lower) => SigSize LMOTS.LMOTS_SHA256_N32_W8 top lower) =
    [1616, 1776, 1936, 3124, 3284, 3284, 3444, 3444, 3604] := by decide

/-- 7, 7.1: with Table 1, a step of a chain hashes 55 bytes, and the index of a chain is at most 264. -/
theorem chains : ∀ P ∈ Table1, 16 + 4 + 2 + 1 + P.n = 55 ∧ P.p ≤ 265 := by decide

/-! ## Hash formats -/

/-- 9.1: what follows `I` and the 32-bit number in each of the six formats, up to byte 22. -/
inductive Format [LMOTS.ParameterSet]
  | chain (i : Fin p) (j : Fin (2 ^ w - 1)) | pblc | mesg | leaf | intr | seed (i : Fin p)

def Format.head [LMOTS.ParameterSet] : Format → Bytes
  | chain i j => have := LMOTS.bounds; u16str i ++ u8str j
  | pblc => u16str D_PBLC
  | mesg => u16str D_MESG
  | leaf => u16str D_LEAF
  | intr => u16str D_INTR
  | seed i => have := LMOTS.bounds; u16str i ++ u8str 0xff

/-- These are the inputs to `H` in the closed forms of the algorithms (`LMOTS.K_eq`, `sign_eq` and `candidate_eq`), in
`T` and in Appendix A. -/
theorem Format.used [LMS.ParameterSet] [LMOTS.ParameterSet] (I : Vector Byte 16) (q : Fin (2 ^ 32)) :
    have := LMS.bounds
    have := LMOTS.bounds
    (∀ i j tmp, LMOTS.F I q i tmp j.val =
      LMOTS.H (I ++ u32str q ++ (chain i j).head ++ tmp) (by simp [head]; omega)) ∧
    (∀ y, LMOTS.compress I q y =
      LMOTS.H (I ++ u32str q ++ pblc.head ++ (Vector.ofFn y).flatten) (by simp [head]; omega)) ∧
    (∀ C message (hm : message.length < limit), LMOTS.Q I q C message hm =
      LMOTS.H (I ++ u32str q ++ mesg.head ++ C ++ message) (by simp [head]; omega)) ∧
    (∀ K (q : Fin (2 ^ h)), LMS.T I K (2 ^ h + q) =
      LMS.H (I ++ u32str (2 ^ h + q) ++ leaf.head ++ K q) (by simp [head]; omega)) ∧
    (∀ K r (_ : 1 ≤ r ∧ r < 2 ^ h), LMS.T I K r =
      LMS.H (I ++ u32str r ++ intr.head ++ LMS.T I K (2 * r) ++ LMS.T I K (2 * r + 1)) (by simp [head]; omega)) ∧
    ∀ SEED (q : Fin (2 ^ h)) i, LMS.x SEED I q i =
      LMOTS.H (I ++ u32str q ++ (seed i).head ++ SEED) (by simp [head]; omega) := by
  intro _ _
  refine ⟨fun i j _ => ?_, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => LMS.T_leaf ..,
    fun _ _ hr => LMS.T_interior _ _ hr, fun _ _ _ => by simp [LMS.x, head]⟩
  simp [LMOTS.F, head, show j.val < 256 by omega]

private theorem str_inj {k x y : Nat} {hx hy} (h : (bytesBE (n := k) (.ofNatLT x hx)).toList =
    (bytesBE (n := k) (.ofNatLT y hy)).toList) : x = y := by
  simpa [natOfBytesBE_bytesBE] using congrArg natOfBytesBE h

/-- Two inputs agree in their first 23 bytes only if they have the same `I`, the same `q` or `r`, the same format and
the same `i` and `j`. -/
theorem Format.distinct [LMOTS.ParameterSet] {I I' : Vector Byte 16} {r r' : Fin (2 ^ 32)} {f f' : Format}
    {X X' : Bytes}
    (e : (I ++ u32str r ++ f.head ++ X : Bytes).take 23 = (I' ++ u32str r' ++ f'.head ++ X' : Bytes).take 23) :
    I = I' ∧ r = r' ∧ f = f' := by
  have cut (A X : Bytes) (h : A.length ≤ 23) : (A ++ X).take 23 = A ++ X.take (23 - A.length) := by
    rw [List.take_append, List.take_of_length_le h]
  rw [cut _ _ (by cases f <;> simp [head]), cut _ _ (by cases f' <;> simp [head])] at e
  generalize List.take _ X = X, List.take _ X' = X' at e
  have := LMOTS.bounds
  have : D_PBLC.val = 0x8080 ∧ D_MESG.val = 0x8181 ∧ D_LEAF.val = 0x8282 ∧ D_INTR.val = 0x8383 := by decide
  simp only [List.append_assoc] at e
  have ⟨a, e⟩ := List.append_inj e (by simp)
  have ⟨b, e⟩ := List.append_inj e (by simp)
  refine ⟨Vector.toList_inj.1 a, Fin.ext (str_inj b), ?_⟩
  cases f <;> cases f' <;> simp only [head, List.append_assoc] at e <;>
    have ⟨c, e⟩ := List.append_inj e (by simp) <;> have c := str_inj c <;>
    first
    | rfl
    | omega
    | (have d := str_inj (List.append_inj e (by simp)).1; first | omega | (congr <;> omega))

end Standards.Rfc8554
