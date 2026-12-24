import Vrf.Lattice.Proof.Streams.Words
import Vrf.Math.Streams.Refill
/-! # Writing values into the tries of Uniform(M) that succeed -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset Function
variable {L start size M n : ℕ} {s : Stream L}

theorem fits {j : ℕ} (h : j < (L - start) / size) : start + size * j + size ≤ L := by
  have := Nat.mul_le_mul_left size (Nat.succ_le_of_lt h); have := Nat.mul_div_le (L - start) size
  have : 0 < L - start := Nat.pos_of_ne_zero fun z => by simp [z] at h
  simp only [Nat.mul_succ] at *; omega
theorem word_putWords {x : ℕ → ℕ} {j : ℕ} (h : j < (L - start) / size) (hx : x j < 256 ^ size) :
    word (putWords s start size x) (start + size * j) size = x j := by
  refine word_of_bytes _ hx fun e he => ⟨by have := fits h; omega, ?_⟩
  have a : start + size * j + e - start = e + size * j := by omega
  have d : (e + size * j) / size = j := by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt he, Nat.zero_add]
  simp only [putWords, a, d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  exact if_pos ⟨by omega, h⟩
theorem putWords_congr {s' : Stream L} {x x' : ℕ → ℕ} (h : ∀ j < (L - start) / size, x j = x' j)
    (h' : ∀ k : Fin L, ¬ (start ≤ k ∧ (k - start) / size < (L - start) / size) → s k = s' k) :
    putWords s start size x = putWords s' start size x' := funext fun k => by
  unfold putWords; split_ifs with c
  · rw [h _ c.2]
  · exact h' k c
theorem putWords_self : putWords s start size (fun j => word s (start + size * j) size) = s := funext fun k => by
  unfold putWords; split_ifs with c
  · have z : 0 < size := Nat.pos_of_ne_zero fun z => by simp [z] at c
    have := Nat.div_add_mod (k - start) size
    rw [byte_word s (Nat.mod_lt _ z) (by have := k.isLt; omega) (fits c.2)]
    exact congrArg s (Fin.ext (by simp only; omega))
  · rfl
theorem lt_bits (h : n < M) : n < 2 ^ bits M := lt_of_le_of_lt (by omega) (Nat.lt_size_self (M - 1))
theorem length_tries : (tries s start M).length = room L start M := by simp [tries]
theorem tries_getD {j : ℕ} (h : j < room L start M) :
    (tries s start M).getD j 0 = word s (start + width M * j) (width M) % 2 ^ bits M := by
  simp [tries, List.getD_eq_getElem?_getD, h]
theorem tries_lt : ∀ a ∈ tries s start M, a < 2 ^ bits M := by
  simp only [tries, List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact Nat.mod_lt _ (by positivity)
theorem getD_lt {t : List ℕ} {K : ℕ} (hK : 0 < K) (ht : ∀ a ∈ t, a < K) (j : ℕ) : t.getD j 0 < K := by
  rw [List.getD_eq_getElem?_getD]
  cases h : t[j]? with
  | none => exact hK
  | some a => exact ht a (List.mem_of_getElem? h)
theorem word_putTries {t : List ℕ} (ht : ∀ a ∈ t, a < 2 ^ bits M) {j : ℕ} (h : j < room L start M) :
    word (putTries s start M t) (start + width M * j) (width M) =
      word s (start + width M * j) (width M) / 2 ^ bits M * 2 ^ bits M + t.getD j 0 := by
  refine word_putWords h ?_
  have l := getD_lt (by positivity) ht j
  have w := word_lt s (start + width M * j) (width M)
  obtain ⟨c, hc⟩ : 2 ^ bits M ∣ 256 ^ width M := by
    rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact pow_dvd_pow _ (by unfold width; omega)
  rw [hc] at w ⊢
  have := Nat.mul_le_mul_left (2 ^ bits M) (Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul w))
  rw [Nat.mul_succ, Nat.mul_comm] at this; omega
theorem tries_putTries {t : List ℕ} (ht : ∀ a ∈ t, a < 2 ^ bits M) (hl : t.length = room L start M) :
    tries (putTries s start M t) start M = t := by
  refine List.ext_getElem (length_tries.trans hl.symm) fun j h1 h2 => ?_
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, tries_getD (hl ▸ h2), word_putTries ht (hl ▸ h2),
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (getD_lt (by positivity) ht j)]
theorem putTries_back {t : List ℕ} (ht : ∀ a ∈ t, a < 2 ^ bits M) :
    putTries (putTries s start M t) start M (tries s start M) = s := by
  refine (putWords_congr (fun j h => ?_) fun k c => if_neg c).trans putWords_self
  rw [word_putTries ht h, tries_getD h, Nat.add_comm (_ * _) (t.getD j 0), Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (getD_lt (by positivity) ht j), Nat.zero_add, Nat.div_add_mod']

theorem pass (v : Fin n → Fin M) : ∀ a ∈ List.ofFn fun i => (v i).val, decide (a < M) := by
  simp only [List.forall_mem_ofFn_iff]; exact fun i => decide_eq_true (v i).isLt
theorem refill_lt (v : Fin n → Fin M) : ∀ a ∈ refill (· < M) (tries s start M) (List.ofFn fun i => (v i).val), a < 2 ^ bits M :=
  fun a h => (mem_refill _ _ a h).elim (tries_lt a) fun h => lt_bits (of_decide_eq_true (pass v a h))
theorem tries_fill (v : Fin n → Fin M) :
    tries (fill s start v) start M = refill (· < M) (tries s start M) (List.ofFn fun i => (v i).val) :=
  tries_putTries (refill_lt v) ((length_refill ..).trans length_tries)
/-- The values that `fill` overwrites. -/
def unfill (s : Stream L) (start : ℕ) (v : Fin n → Fin M) : Fin n → Fin M := fun i =>
  ⟨(taken (· < M) (tries s start M) (List.ofFn fun i => (v i).val))[i]'(by simp [length_taken]),
    of_decide_eq_true (taken_pass _ _ (pass v) _ (List.getElem_mem _))⟩
theorem ofFn_unfill (v : Fin n → Fin M) : (List.ofFn fun i => (unfill s start v i).val) =
    taken (· < M) (tries s start M) (List.ofFn fun i => (v i).val) :=
  List.ext_getElem (by simp [length_taken]) fun j _ _ => by simp [unfill]
def fillSwap (L start M n : ℕ) : Swap (Stream L) (Fin n → Fin M) where
  fill s := fill s start
  back s := unfill s start
  fill_fill s v := by
    rw [fill, tries_fill, ofFn_unfill, (refill_taken _ _ (pass v)).1]; exact putTries_back (refill_lt v)
  back_back s v := by
    have := ofFn_unfill (s := fill s start v) (start := start) (unfill s start v)
    rw [tries_fill, ofFn_unfill (s := s), (refill_taken _ _ (pass v)).2] at this
    exact funext fun i => Fin.ext (congrFun (List.ofFn_injective this) i)
theorem repeats_fill (v : Fin n → Fin M) : repeats (fill s start v) start M = repeats s start M := by
  have := congrArg (List.map not) (map_refill (tries s start M) _ (pass v))
  simp only [List.map_map] at this
  have e : (fun a => decide (M ≤ a)) = not ∘ fun a => decide (a < M) := funext fun a => by simp [← decide_not]
  rw [repeats, repeats, tries_fill, e, this]
theorem fill_before (v : Fin n → Fin M) (k : Fin L) (h : k.val < start) : fill s start v k = s k := if_neg fun c => by omega
theorem uniform_fill_late (v : Fin n → Fin M) {i : ℕ} (h : n ≤ i) : uniform (fill s start v) start M i = uniform s start M i := by
  unfold uniform
  rw [tries_fill, filter_refill _ _ (pass v)]
  generalize (tries s start M).filter _ = l
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.length_ofFn]
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
  by_cases c : n ≤ l.length
  · simp [c, h]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
theorem uniform_fill (v : Fin n → Fin M) (h : ¬ RunsOut s start M n) (i : Fin n) : uniform (fill s start v) start M i = v i := by
  unfold uniform RunsOut at *
  rw [tries_fill, filter_refill _ _ (pass v), List.take_of_length_le (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]

theorem each_unif_map {α A : Type} [Fintype A] [Nonempty A] (g : A → α) :
    ((unif (Fin n → A)).map fun v i => g (v i)) = each n fun _ => (unif A).map g := by
  rw [Vrf.Streams.each_map, unif_pi]
theorem tern_eq : ((unif (Fin 255)).map fun v => (v.val : ℤ) % 3 - 1) = tern := by
  rw [← unif_map_equiv (finProdFinEquiv (m := 85) (n := 3)), ← both_unif, PMF.map_comp, tern, interval]
  refine Eq.trans ?_ (congrArg (PMF.map _) (both_snd (unif (Fin 85)) (unif (Fin 3))))
  refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
  refine congrArg (PMF.map · _) (funext fun x => ?_)
  have := x.2.isLt
  simp only [comp, finProdFinEquiv_apply_val]; omega
/-- Any reading of the first `n` ternary draws has its ideal law, within the chance of running out. -/
theorem near_ternary {α γ : Type} {r : (ℕ → ℤ) → α} {law : PMF α} (h : Reads tern n r law) (φ : Stream L → γ)
    (hφ : ∀ s (v : Fin n → Fin 255), φ (fill s start v) = φ s) :
    Near (fun s => r (ternary s start)) φ law (runOut L start 255 n).toReal := by
  refine (fillSwap L start 255 n).near (read := fun s v => r fun i =>
    if h : i < n then ((v ⟨i, h⟩).val : ℤ) % 3 - 1 else ternary s start (n + (i - n))) hφ (fun s v c => congrArg r (funext fun i => ?_))
    fun s => ?_
  · split_ifs with l
    · exact congrArg (· % 3 - 1) (uniform_fill v c ⟨i, l⟩)
    · rw [Nat.add_sub_cancel' (by omega)]; exact congrArg (· % 3 - 1) (uniform_fill_late v (by omega))
  · rw [← h.law fun i => ternary s start (n + i), iid_eq, ← tern_eq, ← each_unif_map, PMF.map_comp, PMF.map_comp]; rfl
end Vrf.Lattice.Streams
