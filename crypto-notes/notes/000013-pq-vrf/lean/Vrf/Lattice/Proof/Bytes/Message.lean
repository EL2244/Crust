import Vrf.Lattice.Proof.Bytes.Keys
/-! # Claims, digits and the first message -/
namespace Vrf.Lattice
open Common
variable {P : Params}

/-! ## Places and units -/
theorem Params.Q_pos : 0 < P.Q := Nat.two_pow_pos _
theorem Params.G_pos : 0 < P.G := Nat.two_pow_pos _
theorem Params.Δ_pos : 0 < P.Δ := Nat.two_pow_pos _
theorem Params.m_mul_places (h : P.m ∣ 8) (n : ℕ) : P.m * P.places n = 8 * n := Nat.mul_div_cancel' (h.mul_right n)
theorem Params.unit_eq {n : ℕ} (h : P.places n ≤ P.logQ) : P.unit n = 2 ^ (P.logQ - P.places n) := Nat.pow_div h two_pos
theorem Params.unit_mul {n : ℕ} (h : P.places n ≤ P.logQ) : P.unit n * 2 ^ P.places n = P.Q := by
  rw [Params.unit_eq h, ← pow_add, Nat.sub_add_cancel h]; rfl
namespace Params.Sized
variable (h : P.Sized) {n : ℕ} (hn : n ≤ P.longest)
include h hn
theorem places_lt : P.places n < P.logQ := (Nat.div_le_div_right (by omega)).trans_lt h.value.2.2.2.2.1
theorem unit_pos : 0 < P.unit n := Params.unit_eq (h.places_lt hn).le ▸ Nat.two_pow_pos _
theorem unit_even : 2 ∣ P.unit n := Params.unit_eq (h.places_lt hn).le ▸ dvd_pow_self 2 (by have := h.places_lt hn; omega)
theorem unit_dvd : P.unit n ∣ P.Q := ⟨_, (Params.unit_mul (h.places_lt hn).le).symm⟩
theorem unit_le_GU : P.unit n ≤ 2 * (P.unit n / 2) ∧ 2 * P.unit n ≤ P.G * P.unit n :=
  ⟨by have := h.unit_even hn; omega, Nat.mul_le_mul_right _ (Nat.le_self_pow h.value.2.2.2.2.2.2.ne' 2)⟩
end Params.Sized
theorem dot_range (b z : Vec P.n6) (i : Fin P.m) : 0 ≤ dot P b z i ∧ dot P b z i < P.Q :=
  have := P.Q_pos; ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-! ## Claims -/
theorem prefixClaim_length (h : P.m ∣ 8) (w : Fin P.m → ℤ) (n : ℕ) : (prefixClaim P w n).length = n := by
  rw [prefixClaim, pack_length, List.length_ofFn, Params.m_mul_places h]; omega
theorem centres_range (h : P.Sized) {claim : Bytes} (hn : claim.length ≤ P.longest) (i : Fin P.m) :
    0 ≤ centres P claim i ∧ centres P claim i < P.Q := by
  refine ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 ?_⟩
  have := unpack_lt (P.places claim.length) claim i
  have := Nat.div_lt_self (h.unit_pos hn) one_lt_two
  rw [← Params.unit_mul (h.places_lt hn).le]; nlinarith
variable (h : P.Sized) {w : Fin P.m → ℤ} (hw : ∀ i, 0 ≤ w i ∧ w i < P.Q) {n : ℕ} (hn : n ≤ P.longest)
include h hw hn in
theorem centres_prefixClaim (i : Fin P.m) : centres P (prefixClaim P w n) i = w i / P.unit n * P.unit n + P.unit n / 2 := by
  have U : (0 : ℤ) < P.unit n := by exact_mod_cast h.unit_pos hn
  have p (i) : 0 ≤ w i / P.unit n := Int.ediv_nonneg (hw i).1 U.le
  rw [centres, prefixClaim_length h.value.2.1, prefixClaim, unpack_pack
    (by rw [List.length_ofFn, Params.m_mul_places h.value.2.1]; exact Dvd.intro _ rfl) fun x hx => ?_,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · push_cast; rw [Int.toNat_of_nonneg (p i)]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Int.toNat_lt (p i), Int.ediv_lt_iff_lt_mul U, mul_comm, ← Nat.cast_mul, Params.unit_mul (h.places_lt hn).le]
    exact (hw i).2
include h hw hn in
/-- The centres lie within U/2 of w. -/
theorem abs_sub_centres (i : Fin P.m) : |w i - centres P (prefixClaim P w n) i| ≤ P.unit n / 2 := by
  have U : (0 : ℤ) < P.unit n := by exact_mod_cast h.unit_pos hn
  have := Int.emod_add_ediv_mul (w i) (P.unit n); have := Int.emod_nonneg (w i) U.ne'; have := Int.emod_lt_of_pos (w i) U
  have := h.unit_even hn
  rw [centres_prefixClaim h hw hn, abs_le]; omega
theorem claimOf_some {claim : Bytes} (e : claimOf P w = some claim) :
    ∃ n, 1 ≤ n ∧ n ≤ P.longest ∧ claim = prefixClaim P w n ∧ Clear P claim := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  rw [List.mem_range'_1] at hn
  exact ⟨n, hn.1, by omega, rfl, of_decide_eq_true (List.find?_some (p := fun c => decide (Clear P c)) e)⟩
theorem claimOf_ok (h : P.m ∣ 8) {claim : Bytes} (e : claimOf P w = some claim) : ClaimOk P claim := by
  obtain ⟨n, h₁, h₂, rfl, h₃⟩ := claimOf_some e
  exact ⟨(prefixClaim_length h w n).symm ▸ h₁, (prefixClaim_length h w n).symm ▸ h₂, h₃⟩

/-! ## Digits -/
theorem top_length (w : Fin P.m → ℤ) : (top P w).length = P.m * P.β / 8 := by rw [top, pack_length, List.length_ofFn]
theorem top_entry {B Q : ℤ} (hB : 0 < B) (hQ : 0 < Q) (a : ℤ) : B * (a % Q) / Q = B * a / Q % B := by
  have h0 := Int.emod_nonneg a hQ.ne'; have h1 := Int.emod_lt_of_pos a hQ
  have e : B * a = B * (a % Q) + B * (a / Q) * Q := by linear_combination -B * Int.emod_add_ediv_mul a Q
  rw [e, Int.add_mul_ediv_right _ _ hQ.ne', Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.ediv_nonneg (by positivity) hQ.le)
    ((Int.ediv_lt_iff_lt_mul hQ).2 (by nlinarith))]
theorem top_congr {w w' : Fin P.m → ℤ} (h : ∀ i, w i ≡ w' i [ZMOD P.Q]) : top P w = top P w' :=
  congrArg (pack _ <| List.ofFn ·) (funext fun i => by rw [h i])
/-- A clear claim fixes the digits of all that lies within GU of its centres, modulo Q. -/
theorem Clear.digits {claim : Bytes} (h : Clear P claim)
    (hw : ∀ i, ∃ e : ℤ, |e| ≤ P.G * P.unit claim.length ∧ w i ≡ centres P claim i + e [ZMOD P.Q]) :
    digits P w = digits P (centres P claim) := by
  choose e he hw using hw
  have Q : (0 : ℤ) < P.Q := by exact_mod_cast P.Q_pos
  refine (top_congr fun i => (hw i).mul_left _).trans (congrArg (pack _ <| List.ofFn ·) (funext fun i => ?_))
  have k (e : ℤ) (he : |e| ≤ P.G * P.unit claim.length) :
      2 ^ P.β * J * (centres P claim i + e) / P.Q = 2 ^ P.β * J * (centres P claim i - P.G * P.unit claim.length) / P.Q := by
    rw [abs_le] at he
    refine le_antisymm ((h i).symm ▸ ?_) ?_ <;> exact Int.ediv_le_ediv Q (by gcongr; linarith)
  have k0 := k 0 (by rw [abs_zero]; positivity)
  rw [top_entry (by positivity) Q, top_entry (by positivity) Q, ← mul_assoc, ← mul_assoc, k _ (he i), ← k0, add_zero]
include h hw hn in
theorem digits_prefixClaim (hc : Clear P (prefixClaim P w n)) : digits P (centres P (prefixClaim P w n)) = digits P w :=
  (hc.digits fun i => ⟨_, (abs_sub_centres h hw hn i).trans (by
    have := (h.unit_le_GU hn).2; rw [prefixClaim_length h.value.2.1, ← Nat.cast_mul]; omega), by rw [add_sub_cancel]⟩).symm

/-! ## The first message -/
variable {K7 K7' : Binding P} {b b' : Vec P.n6} {claim claim' : Bytes} {c c' : Fin P.T → ℤ} {z z' : ℕ → Vec P.n6}
theorem bindPhase_range (hq : 0 < P.q) (K7 : Binding P) (c : ℤ) (z : Vec P.n6) (i : Fin P.bind) (k : Fin 256) :
    0 ≤ bindPhase K7 c z i k ∧ bindPhase K7 c z i k < P.q :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
theorem valuePhase_range (b : Vec P.n6) (claim : Bytes) (c : ℤ) (z : Vec P.n6) (i : Fin P.m) :
    0 ≤ valuePhase b claim c z i ∧ valuePhase b claim c z i < P.Q :=
  have := P.Q_pos; ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
theorem bindCells_length : (bindCells K7 c z).length = P.cell * (256 * P.bind) * P.T :=
  length_rows fun _ => by rw [flatMap_length fun _ => toLE_length .., Vec.list_length]
theorem valueCells_length : (valueCells b claim c z).length = P.logQ / 8 * P.m * P.T :=
  length_rows fun _ => by rw [flatMap_length fun _ => toLE_length .., List.length_ofFn]
/-- The cells of two expansions agree. -/
def SameBind (K7 K7' : Binding P) (c c' : Fin P.T → ℤ) (z z' : ℕ → Vec P.n6) : Prop :=
  ∀ (j : Fin P.T) i k, bindPhase K7 (c j) (z j) i k / P.Δ = bindPhase K7' (c' j) (z' j) i k / P.Δ
def SameValue (b b' : Vec P.n6) (claim : Bytes) (c c' : Fin P.T → ℤ) (z z' : ℕ → Vec P.n6) : Prop :=
  ∀ (j : Fin P.T) i, let GU : ℤ := P.G * P.unit claim.length
    valuePhase b claim (c j) (z j) i - valuePhase b claim (c j) (z j) i % GU =
      valuePhase b' claim (c' j) (z' j) i - valuePhase b' claim (c' j) (z' j) i % GU
theorem Vec.list_map {α : Type} {n : ℕ} (v : Vec n) (f : ℤ → α) :
    v.list.map f = (List.ofFn fun i => List.ofFn fun u : Fin 256 => f (v i u)).flatten := by
  simp only [Vec.list, List.map_flatten, List.map_ofFn]
  exact congrArg (List.flatten <| List.ofFn ·) (funext fun i => List.map_ofFn)
theorem SameBind.cells (e : SameBind K7 K7' c c' z z') : bindCells K7 c z = bindCells K7' c' z' :=
  congrArg (List.flatten <| List.ofFn ·) (funext fun j => by simp only [List.flatMap_def, Vec.list_map, e j])
theorem SameValue.cells (e : SameValue b b' claim c c' z z') : valueCells b claim c z = valueCells b' claim c' z' :=
  congrArg (List.flatten <| List.ofFn ·) (funext fun j => by
    simp only [List.flatMap_def, List.map_ofFn]
    exact congrArg (List.flatten <| List.ofFn ·) (funext fun i => congrArg (toLE _ <| Int.toNat ·) (e j i)))
theorem firstMessage_congr (e : SameBind K7 K7' c c' z z') (e' : SameValue b b' claim c c' z z') :
    firstMessage K7 b claim c z = firstMessage K7' b' claim c' z' := by rw [firstMessage, firstMessage, e.cells, e'.cells]
theorem toLE_toNat_inj {n : ℕ} {a a' : ℤ} (h : 0 ≤ a ∧ a < (256 ^ n : ℕ)) (h' : 0 ≤ a' ∧ a' < (256 ^ n : ℕ))
    (e : toLE n a.toNat = toLE n a'.toNat) : a = a' := by
  have := toLE_inj (by omega) (by omega) e; omega
include h in
theorem bindCells_inj (e : bindCells K7 c z = bindCells K7' c' z') : SameBind K7 K7' c c' z z' := fun j i k => by
  have l (K c z) : ((bindPhase (P := P) K c z).list.flatMap fun φ : ℤ => toLE P.cell (φ / P.Δ).toNat).length = _ :=
    (flatMap_length (fun _ => toLE_length ..) _).trans (by rw [Vec.list_length])
  have e := flatMap_inj (fun _ _ => by simp) (by simp) (congrFun (rows_inj (fun _ => (l ..).trans (l ..).symm) e) j)
  rw [Vec.list_map, Vec.list_map] at e
  have e := congrFun (List.ofFn_injective (congrFun (rows_inj (fun _ => List.length_ofFn.trans List.length_ofFn.symm) e) i)) k
  have D : (0 : ℤ) < P.Δ := by exact_mod_cast P.Δ_pos
  have r (φ : ℤ) (hφ : 0 ≤ φ ∧ φ < P.q) : 0 ≤ φ / P.Δ ∧ φ / P.Δ < (256 ^ P.cell : ℕ) := by
    refine ⟨Int.ediv_nonneg hφ.1 D.le, lt_of_le_of_lt (Int.ediv_le_of_le_mul D ?_) (Int.ofNat_lt.2 h.prime.2.2)⟩
    have := h.prime.1; rw [← Nat.cast_mul]; omega
  exact toLE_toNat_inj (r _ (bindPhase_range h.q_pos ..)) (r _ (bindPhase_range h.q_pos ..)) e
include h in
theorem valueCells_inj (hn : claim.length ≤ P.longest) (e : valueCells b claim c z = valueCells b' claim c' z') :
    SameValue b b' claim c c' z z' := fun j i => by
  have l (b c z) : ((List.ofFn (valuePhase (P := P) b claim c z)).flatMap fun ψ : ℤ =>
      toLE (P.logQ / 8) (ψ - ψ % (P.G * P.unit claim.length)).toNat).length = _ :=
    (flatMap_length (fun _ => toLE_length ..) _).trans (by rw [List.length_ofFn])
  have e := flatMap_inj (fun _ _ => by simp) (by simp) (congrFun (rows_inj (fun _ => (l ..).trans (l ..).symm) e) j)
  rw [List.map_ofFn, List.map_ofFn] at e
  have D : (0 : ℤ) < P.G * P.unit claim.length := by exact_mod_cast Nat.mul_pos P.G_pos (h.unit_pos hn)
  have r (ψ : ℤ) (hψ : 0 ≤ ψ ∧ ψ < P.Q) :
      0 ≤ ψ - ψ % (P.G * P.unit claim.length) ∧ ψ - ψ % (P.G * P.unit claim.length) < (256 ^ (P.logQ / 8) : ℕ) := by
    have := Int.emod_nonneg ψ D.ne'
    have := Int.emod_add_mul_ediv ψ (P.G * P.unit claim.length)
    have := mul_nonneg D.le (Int.ediv_nonneg hψ.1 D.le)
    rw [pow_256, Nat.mul_div_cancel' h.value.1]
    exact ⟨by linarith, lt_of_le_of_lt (by linarith) hψ.2⟩
  exact toLE_toNat_inj (r _ (valuePhase_range ..)) (r _ (valuePhase_range ..)) (congrFun (List.ofFn_injective e) i)
include h in
/-- The first message determines the claim and all cells. -/
theorem firstMessage_inj (hn : claim.length ≤ P.longest) (hn' : claim'.length ≤ P.longest)
    (e : firstMessage K7 b claim c z = firstMessage K7' b' claim' c' z') :
    claim = claim' ∧ SameBind K7 K7' c c' z z' ∧ SameValue b b' claim c c' z z' := by
  simp only [firstMessage, List.append_assoc] at e
  obtain ⟨e₁, e⟩ := List.append_inj e (by simp)
  have := h.value.2.2.2.2.2.1
  obtain ⟨rfl, e⟩ := List.append_inj e (toLE_inj (n := 2) (by omega) (by omega) e₁)
  obtain ⟨e₂, e₃⟩ := List.append_inj e (bindCells_length.trans bindCells_length.symm)
  exact ⟨rfl, bindCells_inj h e₂, valueCells_inj h hn e₃⟩
theorem challenge_bit (s : P.Stream) (j : Fin P.T) : challenge s j = 0 ∨ challenge s j = 1 := by unfold challenge; omega
end Vrf.Lattice
