import MerklePuzzles.Cost.Sums

/-! # Powers, logarithms, digits and searches are local -/

noncomputable section
namespace MerklePuzzles

variable [Scale] {m k B : ℕ → ℕ} {a : ℝ}

theorem Poly.exists_lt_two_pow (h : Poly m) : ∃ c : ℕ, ∀ N, m N < 2 ^ (c * logScale N) := by
  obtain ⟨c, lt⟩ := h.exists_lt_pow
  refine ⟨2 * c, fun N => (lt N).trans_le ?_⟩
  have := scale_lt_two_pow N
  have : 2 ^ 1 ≤ 2 ^ logScale N := Nat.pow_le_pow_right two_pos (Nat.succ_pos _)
  rw [Nat.mul_comm _ (logScale N), pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

instance [h : Grows m a] : Small fun N => Nat.log (k N) (m N) :=
  let ⟨c, lt⟩ := h.poly.exists_lt_two_pow
  .of_le (fun N => c * logScale N) fun N => by
    rcases le_or_gt (k N) 1 with base | base
    · simp [Nat.log_of_left_le_one base]
    rcases eq_or_ne (m N) 0 with zero | pos
    · simp [zero]
    exact (Nat.log_lt_of_lt_pow pos ((lt N).trans_le (Nat.pow_le_pow_left base _))).le

variable [Model] {I J X : ℕ → Type} [∀ N, Stored (X N)] {u v : ∀ N, X N → ℕ}

namespace Local

/-- A power that fits in a word. -/
theorem pow (poly : Poly B) (le : ∀ N x, u N x ^ v N x ≤ B N) (hu : Local u := by locality)
    (hv : Local v := by locality) :
    Local fun N x => u N x ^ v N x := by
  obtain ⟨c, lt⟩ := poly.exists_lt_two_pow
  have loop := Fast.loop_of_bound (a := 0) (X := fun N => {p : ℕ × ℕ // p.1 ^ p.2 ≤ B N}) (fun N => c * logScale N + 1)
    (fun _ p t => p.val.1 ^ min t p.val.2) (next := fun _ p => if p.2.1 < p.1.val.2 then p.2.2 * p.1.val.1 else p.2.2)
    ((Fast.of_local (f := fun _ _ => 1)).of_eq fun _ _ => by simp) .of_local
    (fun N p t _ => by
      dsimp only
      split_ifs
      · rw [← pow_succ]; congr 1; omega
      · congr 1; omega)
    (poly.add (.infer fun _ => 1)) fun N ⟨(b, e), (le : b ^ e ≤ _)⟩ t _ i => by
      show (if i = 0 then b ^ min t e else 0) ≤ B N + 1
      split_ifs
      · rcases Nat.eq_zero_or_pos b with rfl | pos
        · cases min t e <;> simp
        · exact (Nat.pow_le_pow_right pos (min_le_right ..)).trans (by omega)
      · omega
  refine (loop.toLocal.comp ((hu.pair hv).subtype_mk (mem := le))).of_eq fun N x => ?_
  dsimp only
  rcases le_or_gt (v N x) (c * logScale N + 1) with few | many
  · rw [min_eq_right few]
  -- With so large an exponent, the base is 0 or 1.
  have : u N x < 2 := lt_of_pow_lt_pow_left₀ (v N x) (Nat.zero_le _)
    (((le N x).trans_lt (lt N)).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  rw [min_eq_left many.le]
  obtain h | h : u N x = 0 ∨ u N x = 1 := by omega
  · rw [h, zero_pow (by omega), zero_pow (by omega)]
  · rw [h, one_pow, one_pow]

/-- Dropping digits. The power need not fit in a word. -/
theorem div_pow (T : ℕ → ℕ) [Param T] [Small T] {w : ∀ N, X N → ℕ} (poly : Poly B) (le : ∀ N x, w N x ≤ B N)
    (few : ∀ N x, v N x ≤ T N) (hw : Local w := by locality) (hu : Local u := by locality)
    (hv : Local v := by locality) :
    Local fun N x => w N x / u N x ^ v N x := by
  have loop := Fast.loop_of_bound (a := 0) (X := fun N => {w : ℕ // w ≤ B N} × ℕ × ℕ) T
    (fun _ p t => p.1.val / p.2.1 ^ min t p.2.2) (next := fun _ p => if p.2.1 < p.1.2.2 then p.2.2 / p.1.2.1 else p.2.2)
    ((Fast.of_local (f := fun _ p => p.1.val)).of_eq fun _ _ => by simp) .of_local
    (fun N p t _ => by
      dsimp only
      split_ifs
      · rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
      · congr 2; omega)
    poly fun N p t _ i => by
      show ite _ _ _ ≤ _
      split_ifs
      exacts [(Nat.div_le_self ..).trans p.1.2, Nat.zero_le _]
  exact (loop.toLocal.comp ((hw.subtype_mk (mem := le)).pair (hu.pair hv))).of_eq fun N x => by
    dsimp only; rw [min_eq_right (few N x)]

/-- Dropping digits, when the types show that the number and the count of digits are in range. -/
@[locality] theorem fin_div_pow [Grows m a] [Param k] [Small k] {w : ∀ N, X N → Fin (m N)} {i : ∀ N, X N → Fin (k N)}
    (hw : Local w) (hu : Local u) (hi : Local i) : Local fun N x => (w N x).val / u N x ^ (i N x).val :=
  div_pow k (.infer m) (fun N x => (w N x).2.le) fun N x => (i N x).2.le

end Local

namespace Param

theorem of_local (poly : Poly m) (h : Local fun N (_ : Unit) => m N) : Param m :=
  let ⟨_, runs, spec⟩ := (Fast.of_local (a := 0) h).routine
  ⟨(Model.comp (Model.const 0) runs).of_eq fun N _ => congrFun (spec N ()), poly⟩

theorem pow [Param m] [Param k] (poly : Poly fun N => m N ^ k N) : Param fun N => m N ^ k N :=
  of_local poly (.pow poly (fun _ _ => le_rfl) (.param m) (.param k))

/-- The least number with a local property, if it is `n ^ o(1)`. -/
theorem least (B : ℕ → ℕ) [bound : Param B] [Small B] (p : ∀ N, Fin (B N) → Prop) (le : ∀ N, m N ≤ B N)
    (spec : ∀ N (i : Fin (B N)), m N ≤ i ↔ ∃ j ≤ i, p N j) (h : Local p := by locality) : Param m := by
  classical
  refine of_local (bound.poly.of_le le)
    (.formula (fun N _ => ∑ i : Fin (B N), if ∃ j ≤ i, p N j then 0 else 1) fun N _ => ?_)
  simp only [← spec]
  rw [← Finset.sum_range fun i => if m N ≤ i then 0 else 1, ← Nat.add_sub_cancel' (le N), Finset.sum_range_add,
    Finset.sum_congr rfl fun i hi => ite_eq_right (not_le.2 (Finset.mem_range.1 hi))]
  simp

theorem log [h : Param m] [Param k] (base : ∀ N, 2 ≤ k N) : Param fun N => Nat.log (k N) (m N) := by
  obtain ⟨c, lt⟩ := h.poly.exists_lt_two_pow
  have iff (N i : ℕ) : Nat.log (k N) (m N) ≤ i ↔ m N / k N ^ i < k N := by
    have := base N
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
    rcases eq_or_ne (m N) 0 with zero | pos
    · simp only [zero, Nat.log_zero_right, Nat.zero_le, true_iff]; positivity
    · rw [← Nat.log_lt_iff_lt_pow this pos, Nat.lt_succ_iff]
  refine least (fun N => c * logScale N) (fun N i => m N / k N ^ i.val < k N) (fun N => (iff ..).2 ?_)
    (fun N i => ⟨fun le => ⟨i, le_rfl, (iff ..).1 le⟩, fun ⟨j, le, h⟩ => ((iff ..).2 h).trans le⟩)
    ((Local.div_pow (fun N => c * logScale N) h.poly (fun _ _ => le_rfl) (fun _ i => i.2.le) (.param m) (.param k)
      Local.id.fin_val).lt (.param k))
  rw [Nat.div_eq_of_lt ((lt N).trans_le (Nat.pow_le_pow_left (base N) _))]
  exact two_pos.trans_le (base N)

end Param

/-- Vectors can serve as positions, if there are polynomially many. -/
instance [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [Index I] [Few I] [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J]
    [h : Count (fun N => I N → J N) a] : Index fun N => I N → J N := by
  have grows : Grows (fun N => count (J N) ^ count (I N)) a := h.grows
  have power : Local fun N (p : (I N → J N) × Fin (count (I N))) => count (J N) ^ p.2.val :=
    .pow grows.poly fun N p => Nat.pow_le_pow_right (number (p.1 (number.symm p.2))).pos p.2.2.le
  have digit : Local fun N (p : (I N → J N) × Fin (count (I N))) => (number (p.1 (number.symm p.2))).val := by locality
  have digit' : Local fun N (p : Fin (count (J N) ^ count (I N)) × I N) =>
      p.1.val / count (J N) ^ (number p.2).val % count (J N) :=
    (Local.fin_div_pow Local.id.fst (.param _) Local.id.snd.toNumber).mod (.param _)
  exact ⟨Param.pow grows.poly, Local.recode (f := fun N (f : I N → J N) =>
    ∑ i : Fin (count (I N)), (number (f (number.symm i))).val * count (J N) ^ i.val) (.sum (.table (digit.mul power)))
    fun N f => congrArg Words.single (number_table f).symm, .table (Local.ofNumber (J := J) (digit'.recode
      (g := fun _ p => finFunctionFinEquiv.symm p.1 (number p.2)) fun _ _ => rfl))⟩

end MerklePuzzles
