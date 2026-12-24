import Vrf.Transparency.Proof.BytesSteps
import Vrf.Transparency.Proof.AsconCall
/-! The S-boxes, the cipher and the product by a constant, as the builder makes them. -/
noncomputable section
namespace Vrf.Transparency.Bytes.Gates
open Vrf.Vole Vrf.Math
open Vrf.Ascon (State layer const fwd)
variable {rows keys n c D : ℕ} {ns : List Node} {s : List ℕ} {Y : Type} {env : Y → ℕ → F2} {S : Y → State F2} {x : Built}

/-- The layer of AND gates. -/
def andLayer (x : Built) : Built := (List.range 320).foldl (init := (x.1, [])) fun y i =>
  let u := gate 3 x.2[(i + 64) % 320]! x.2[(i + 128) % 320]! y.1
  let v := gate 2 u.2 x.2[(i + 128) % 320]! u.1
  let w := gate 2 v.2 x.2[i]! v.1
  (w.1, y.2 ++ [w.2])
theorem sbox_eq (one r) : sbox one x r = addConst one (mix (mix (mix (andLayer
    (addConst one (mix (mix (mix x 0 4) 4 3) 2 1) ((Ascon.rc r).toNat <<< 128))) 1 0) 0 4) 3 2) ((2 ^ 64 - 1) <<< 128) := rfl
def chi (v : Fin 5 → F2) : Fin 5 → F2 := fun a => v (a + 1) * v (a + 2) + v (a + 2) + v a
theorem Levels.le (h : Levels D ns) {a} (m : a ∈ ands ns) : a.depth ≤ D := by
  have := List.mem_map_of_mem (f := Node.depth) m
  rw [show (ands ns).map Node.depth = _ from h] at this
  simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at this
  omega
theorem After.andLayer (h : After rows keys env n D x S) (onto : S.Surjective) :
    After rows keys env (n + 3 * 320) (D + 1) (andLayer x) fun y => layer chi (S y) := by
  have := build (c := 3) (G := fun i y => fl (layer chi (S y)) i) (D := D + 1) (env := env) (fun i =>
    [⟨3, min x.2[(i + 64) % 320]! x.2[(i + 128) % 320]!, max x.2[(i + 64) % 320]! x.2[(i + 128) % 320]!, D + 1⟩]) h.wf
    (step := fun y i => let u := gate 3 x.2[(i + 64) % 320]! x.2[(i + 128) % 320]! y.1
      let v := gate 2 u.2 x.2[(i + 128) % 320]! u.1
      let w := gate 2 v.2 x.2[i]! v.1
      (w.1, y.2 ++ [w.2])) fun i hi z g => ?_
  · rw [Gates.andLayer]
    refine ⟨this.1.wf, by have := this.1.len; have := h.len; omega, ?_, this.2⟩
    rw [Levels, this.1.new, List.map_append, h.levels, List.range_succ (n := D), List.flatMap_append, List.flatMap_singleton]
    refine congrArg _ ?_
    refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, ← List.map_eq_flatMap, List.length_map, List.length_range], fun b m => ?_⟩
    simp only [List.mem_map, List.mem_flatMap, List.mem_singleton] at m
    obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := m; rfl
  have f := (h.flat.mono g.pre).2
  obtain ⟨g1, v1⟩ := (f ((i + 64) % 320) (by omega)).and g.wf (f ((i + 128) % 320) (by omega)) fun m => by
    rw [g.new] at m
    rcases List.mem_append.1 m with m | m
    · exact absurd (h.levels.le m) (by simp)
    · simp only [List.mem_flatMap, List.mem_range, List.mem_singleton, Node.mk.injEq, true_and, and_true] at m
      obtain ⟨j, l, m⟩ := m
      have t a b := h.inj onto (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega))
      have := t (i + 64) (j + 64); have := t (i + 64) (j + 128); have := t (i + 128) (j + 64)
      omega
  obtain ⟨g2, v2⟩ := v1.xor g1.wf ((f ((i + 128) % 320) (by omega)).mono g1.pre)
  obtain ⟨g3, v3⟩ := v2.xor g2.wf ((f i hi).mono (g1.pre.trans g2.pre))
  rw [max_eq_left D.le_succ, max_eq_left D.le_succ] at v3
  refine ⟨_, rfl, (g1.trans g2).trans g3, v3.congr fun y => ?_⟩
  obtain ⟨a, j, rfl⟩ := split320 hi
  have := j.val_lt
  rw [show (64 * a + j.val + 64) % 320 = 64 * (a + 1).val + j.val by rw [Fin.val_add]; simp; omega,
    show (64 * a + j.val + 128) % 320 = 64 * (a + 2).val + j.val by rw [Fin.val_add]; simp; omega]
  simp only [fl_at]; rfl
theorem layer_onto {f : (Fin 5 → F2) → Fin 5 → F2} (h : f.Surjective) : (layer f).Surjective := fun t => by
  choose g e using h
  exact ⟨layer g t, Ascon.layer_layer f g e t⟩
theorem bit_lane {w : ℕ} (h : w < 2 ^ 64) (a : Fin 5) (j : ZMod 64) :
    bit (w <<< 128) (64 * a + j.val) = if a = 2 then bit w j.val else 0 := by
  have := j.val_lt
  rw [bit, Nat.testBit_shiftLeft]
  by_cases e : a = 2
  · subst e; simp [bit]
  · rw [if_neg e]
    have : a.val ≠ 2 := fun c => e (Fin.ext c)
    by_cases c : 128 ≤ 64 * a + j.val
    · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; simp
    · simp [c]
theorem After.sbox (h : After rows keys env n D x S) (one : ∀ y, env y (rows + keys) = 1) (onto : S.Surjective) (r : ℕ) :
    After rows keys env (n + 1984) (D + 1) (sbox (rows + keys) x r) fun y => layer Ascon.sbox (S y + const r) := by
  have a := ((((h.mix 0 4 (by decide)).mix 4 3 (by decide)).mix 2 1 (by decide)).addConst one ((Ascon.rc r).toNat <<< 128)).congr
    (S' := fun y => layer (mixed 2 1 ∘ mixed 4 3 ∘ mixed 0 4) (S y + const r)) le_rfl fun y => by
      ext a j
      rw [bit_lane (Ascon.rc r).isLt]
      fin_cases a <;> simp [layer, mixed, Ascon.column, const, bit, add_right_comm, BitVec.testBit_toNat]
  have b := a.andLayer ((layer_onto (by decide)).comp ((Equiv.addRight _).surjective.comp onto))
  rw [sbox_eq]
  refine ((((b.mix 1 0 (by decide)).mix 0 4 (by decide)).mix 3 2 (by decide)).addConst one _).congr (by omega) fun y => ?_
  ext a j
  have : bit (2 ^ 64 - 1) j.val = 1 := by rw [← testBit_iff, Nat.testBit_two_pow_sub_one]; simpa using j.val_lt
  rw [bit_lane (by omega), this]
  exact (by decide +kernel : ∀ (v : Fin 5 → F2) a, mixed 3 2 (mixed 0 4 (mixed 1 0 (chi (mixed 2 1 (mixed 4 3 (mixed 0 4 v)))))) a +
    (if a = 2 then 1 else 0) = Ascon.sbox v a) (Ascon.column (S y + const r) j) a
theorem After.encrypt (h : After rows keys env n D x S) (one : ∀ y, env y (rows + keys) = 1) (onto : S.Surjective) (long : Bool) (k : ℕ)
    (hk : k + keyBits long ≤ rows + keys) (κ : Nets.KeyBit long → F2) (hκ : ∀ y (i : Nets.KeyBit long), env y (k + i) = κ i) :
    After rows keys env (n + 33160) (D + 12) (encrypt long (rows + keys) x k) fun y =>
      Ascon.perm (S y + Nets.keyIn κ) + Ascon.lin (Nets.keyOut κ) := by
  have w (y a) (j : ZMod 64) (l : 64 * a + j.val < keyBits long) : env y (k + (64 * a + j.val)) = Nets.word κ a j :=
    (hκ y ⟨_, l⟩).trans (by rw [Nets.word, dif_pos (show _ < 128 + _ from l)])
  have b : 128 ≤ keyBits long := Nat.le_add_right ..
  have a : After rows keys env (n + 136) D (if long then Bytes.add (Bytes.add (Bytes.add x 0 (.range' k 64)) 256 (.range' (k + 64) 64))
      128 (.range' (k + 128) 8) else Bytes.add (Bytes.add x 64 (.range' k 64)) 128 (.range' (k + 64) 64))
      fun y => S y + Nets.keyIn κ := by
    cases long
    · refine ((h.add 64 k 64 (by omega) (by omega)).add 128 (k + 64) 64 (by omega) (by omega)).congr (by omega) fun y => ?_
      ext a j
      have := j.val_lt
      have := w y 0 j (by omega); have := w y 1 j (by omega)
      fin_cases a <;> simp only <;> split_ifs <;> first | omega | simp_all [Nets.keyIn, add_assoc]
    · refine (((h.add 0 k 64 (by omega) (by omega)).add 256 (k + 64) 64 (by omega) (by omega)).add 128 (k + 128) 8 (by omega)
        hk).congr (by omega) fun y => ?_
      ext a j
      have := j.val_lt
      have := w y 0 j (by omega); have := w y 1 j (by omega)
      have : Nets.word κ 2 j = if 128 + j.val < 136 then env y (k + (128 + j.val)) else 0 := by
        split
        · exact (w y 2 j ‹_›).symm
        · rw [Nets.word, dif_neg (by simp; omega)]
      fin_cases a <;> simp only <;> split_ifs <;> first | omega | simp_all [Nets.keyIn, add_assoc]
  rw [Bytes.encrypt]
  refine (foldl_range (fun r z => After rows keys env (n + 136 + 2752 * r) (D + r) z fun y =>
    fwd 0 r (S y + Nets.keyIn κ) + if r = 12 then Ascon.lin (Nets.keyOut κ) else 0) 12 (a.congr le_rfl fun y => by simp [fwd])
    fun r hr z h => ?_).congr (by omega) fun y => by rw [Ascon.perm_eq]; rfl
  have u := (h.congr (S' := fun y => fwd 0 r (S y + Nets.keyIn κ)) le_rfl fun y => by rw [if_neg hr.ne, add_zero]).sbox one
    ((Ascon.rounds 0 r).surjective.comp ((Equiv.addRight _).surjective.comp onto)) r
  dsimp only
  split
  · refine (u.add 192 k 128 (by omega) (by omega)).linear.congr (by omega) fun y => ?_
    rw [if_pos (by omega), fwd, Ascon.round, zero_add, ← Ascon.lin_add]
    congr 1; ext a j
    have := j.val_lt
    have := w y 0 j (by omega); have := w y 1 j (by omega)
    rw [Pi.add_apply, Pi.add_apply]; congr 1
    fin_cases a <;> simp only <;> split_ifs <;>
      first | omega | simp_all [Nets.keyOut, show 256 + j.val - 192 = 64 + j.val by omega]
  · exact u.linear.congr (by omega) fun y => by rw [if_neg (by omega), fwd, Ascon.round, zero_add, add_zero]
end Vrf.Transparency.Bytes.Gates
