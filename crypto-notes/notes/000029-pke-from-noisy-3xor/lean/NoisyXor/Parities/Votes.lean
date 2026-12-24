import NoisyXor.Parities.Challenge
import NoisyXor.Parities.Makes
import Shared.Cryptography.OneWay.Counting
import Shared.Cryptography.OneWay.Losses
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Cube

/-! # From a predictor to a block of the key (Lemma 9.5)

Shift the positions of each block, and add a known random string to the key. After this disguise, a batch and any tuple of
our choice look like a fresh instance. So the predictor works for *every* key and tuple, and each batch gives an
independent vote for the true value. Varying one position of the tuple reveals its block, up to a constant.

The paper shifts only one block, and takes the other positions from a further sample. Shifting all blocks saves that
sample. -/

noncomputable section
namespace NoisyXor.Parities
open Complexity Cryptography

variable {G : GateSet} {H : Type} [Fintype H] {u M N l E s τ : ℕ} {μ : ℝ}

/-- The paper's `x⟨a⟩`. -/
def trueValue (x : H → Str u → F2) (a : H → Str u) : F2 := ∑ h, x h (a h)

/-! ## The disguise -/

section
variable (shift : H → Str u) (mask x : H → Str u → F2)

def disguise (p : (H → Str u) × F2) : (H → Str u) × F2 := (p.1 + shift, p.2 + trueValue mask (p.1 + shift))

def disguisedKey : H → Str u → F2 := (fun h v => x h (v - shift h)) + mask

theorem trueValue_disguisedKey (a : H → Str u) :
    trueValue (disguisedKey shift mask x) (a + shift) = trueValue x a + trueValue mask (a + shift) := by
  simp only [trueValue, disguisedKey, Pi.add_apply, add_sub_cancel_right, Finset.sum_add_distrib]

theorem paritySample_disguise :
    (paritySample μ x).map (disguise shift mask) = paritySample μ (disguisedKey shift mask x) := by
  conv_rhs => rw [paritySample, ← law_add_right shift, law_bind]
  simp only [paritySample, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun a => (bernoulliBit μ).map_congr fun e => Prod.ext rfl ?_
  exact (add_right_comm ..).trans (congrArg (· + e) (trueValue_disguisedKey shift mask x a).symm)

end

/-! ## Votes -/

variable (C : Batch H u M × (H → Str u) → F2)

/-- The vote of one batch for the true value of the tuple `a`. -/
def vote (a : H → Str u) (batch : Batch H u M) : Law F2 :=
  (unif (H → Str u)).bind fun shift => (unif (H → Str u → F2)).map fun mask =>
    C (fun j => disguise shift mask (batch j), a + shift) + trueValue mask (a + shift)

/-- For every key and every tuple, a vote is as good as the predictor is on average. -/
theorem correlation_vote (x : H → Str u → F2) (a : H → Str u) :
    ((((paritySample μ x).iid (Fin M)).bind (vote C a)).ex fun b => bitSign (b + trueValue x a)) = correlation μ C := by
  let gain (x : H → Str u → F2) (a : H → Str u) : ℝ :=
    ((paritySample μ x).iid (Fin M)).ex fun batch => bitSign (C (batch, a) + trueValue x a)
  calc _ = (unif _).ex fun shift => (unif _).ex fun mask => gain (disguisedKey shift mask x) (a + shift) := by
        simp only [vote, Law.ex_bind, Law.ex_map]
        refine (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun shift => (Law.ex_comm _ _ _).trans <|
          Law.ex_congr _ fun mask => ?_
        simp only [gain, Law.iid, ← paritySample_disguise, Law.pi_map, Law.ex_map, trueValue_disguisedKey]
        exact Law.ex_congr _ fun batch => congrArg bitSign (by ring)
    _ = (unif _).ex fun shift => (unif _).ex fun x => gain x (a + shift) :=
        Law.ex_congr _ fun shift => ex_unif_comp (law_add_left fun h v => x h (v - shift h)) fun x => gain x (a + shift)
    _ = (unif _).ex fun a => (unif _).ex fun x => gain x a := ex_unif_comp (law_add_left a) fun a => (unif _).ex (gain · a)
    _ = correlation μ C := (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun x => Law.ex_comm _ _ _)

/-- The majority of the votes of `N` batches. -/
def elect (a : H → Str u) (batches : Fin N → Batch H u M) : Law F2 := (Law.pi fun n => vote C a (batches n)).map majority

variable {C}

theorem pr_elect_wrong (predicts : 1 / 2 ^ l ≤ correlation μ C) (votes : 2 * (2 ^ l) ^ 2 * E ≤ N) (x : H → Str u → F2)
    (a : H → Str u) :
    ((((paritySample μ x).iid (Fin M)).iid (Fin N)).bind (elect C a)).pr (· ≠ trueValue x a) ≤ 1 / 2 ^ E := by
  have right := correlation_vote (μ := μ) C x a
  simp only [bitSign_add] at right
  rw [Law.ex_bitSign_mul _ (fun b : F2 => b) fun _ => trueValue x a] at right
  have tail := Law.hoeffding_majority (fun _ : Fin N => ((paritySample μ x).iid (Fin M)).bind (vote C a))
    (fun _ b => b = trueValue x a) (ε := 1 / 2 ^ l / 2) (fun _ => by linarith) (by positivity)
  refine le_trans ?_ (tail.trans (exp_neg_le_one_div_two_pow ?_))
  · rw [Law.pi_bind, Law.pr_bind, Law.pr_bind]
    simp only [elect, Law.pr_map]
    exact Law.ex_mono _ fun batches => Law.pr_mono _ fun _ => two_mul_card_le_of_majority_ne
  · calc (E : ℝ) = 2 * (2 * (2 ^ l) ^ 2 * E) * (1 / 2 ^ l / 2) ^ 2 := by field_simp
      _ ≤ _ := by rw [Fintype.card_fin]; gcongr; exact_mod_cast votes

theorem hasProbCirc_elect (hC : HasCircWith G C s) (short : len ((H → Str u) × F2) ≤ τ) (hM : M ≤ 2 ^ τ) (hN : N ≤ 2 ^ τ)
    (a : H → Str u) : HasProbCirc G (elect (N := N) C a) ((s + 31) * (2 ^ τ) ^ 4) := by
  classical
  have one : HasProbCirc G (vote C a) (s + M * (3 * (2 ^ τ) ^ 2) + 1) := .advice _ fun shift => .of_coins _ fun mask => by
    have table := (HasCirc.table (disguise shift mask)).mono (table_size short short)
    have all := HasCirc.pi_const (f := fun (batch : Batch H u M) j => disguise shift mask (batch j))
      fun j => table.comp_proj (by fun_prop)
    exact ((hC.comp (all.prodMk ((IsProj.const (a + shift)).hasCirc (s := 0))).with).op (· + ·)
      ((IsProj.const _).with (s := 0))).mono (by simp)
  have all := HasProbCirc.pi (G := G) (k := fun (batches : Fin N → Batch H u M) n => vote C a (batches n))
    fun n => one.comp_proj (by fun_prop)
  have count := hasCirc_majority_of (b := fun n (y : Str N) => y n) (s := 0) (fun n => IsProj.hasCirc (by fun_prop)) le_rfl
  refine (all.map count.with).mono ?_
  have pos : 1 ≤ 2 ^ τ := Nat.two_pow_pos τ
  rw [Fintype.card_fin]
  generalize 2 ^ τ = T at *
  have cube : 1 ≤ T ^ 3 := Nat.pow_pos pos
  calc _ ≤ T * (s * T ^ 3 + T * (3 * T ^ 2) + T ^ 3) + (T * 0 + (3 * T) ^ 3 * T) := by
        gcongr ?_ * (?_ + ?_ * _ + ?_) + (?_ * 0 + ?_)
        · exact Nat.le_mul_of_pos_right _ cube
        · exact (Nat.pow_le_pow_left (by omega) 3).trans (Nat.le_mul_of_pos_right _ pos)
    _ = _ := by ring

/-- Changing one position of a tuple changes one summand. -/
theorem trueValue_update [DecidableEq H] (x : H → Str u → F2) (i : H) (v : Str u) :
    trueValue x (Function.update 0 i v) = x i v + ∑ h ∈ Finset.univ.erase i, x h 0 := by
  rw [trueValue, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun h hh => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)]; rfl)

/-- **Lemma 9.5.** A predictor turns parity samples into block `i` of their key, given one bit `c` of advice. -/
theorem Makes.block [DecidableEq H] {K α : Type} [Bits α] {good : K → Prop} {source : K → Law α} {key : K → H → Str u → F2}
    {m t : ℕ} (h : Makes G good source (fun x => paritySample μ (key x)) m (t * (2 ^ τ) ^ 3) (1 / 2 ^ E))
    (hC : HasCircWith G C s) (predicts : 1 / 2 ^ l ≤ correlation μ C) (votes : 2 * (2 ^ l) ^ 2 * E ≤ N)
    (short : len ((H → Str u) × F2) ≤ τ) (hu : u ≤ τ) (hM : M ≤ 2 ^ τ) (hN : N ≤ 2 ^ τ)
    (i : H) {c : F2} (advice : ∀ x, good x → ∑ h ∈ Finset.univ.erase i, key x h 0 = c) :
    Makes G good source (fun x => .pure (key x i)) (N * (M * m)) ((s + t + 32) * (2 ^ τ) ^ 5) ((N * M + 2 ^ u) / 2 ^ E) := by
  let readBit (batches : Fin N → Batch H u M) (v : Str u) : Law F2 := (elect C (Function.update 0 i v) batches).map (· - c)
  have gate : HasCirc (fun b : F2 => b - c) 1 := IsProj.op (· - ·) .id (.const c)
  have circuit := HasProbCirc.pi (G := G) (k := readBit) fun v => (hasProbCirc_elect hC short hM hN _).map gate.with
  refine ((((h.iid M).iid N).bind circuit).close (δ' := 2 ^ u * (1 / 2 ^ E)) fun x hx => ?_).mono ?_ (le_of_eq (by ring))
  · let out := (((paritySample μ (key x)).iid (Fin M)).iid (Fin N)).bind fun batches => Law.pi (readBit batches)
    have each (v : Str u) : (out.pr fun y => y v ≠ key x i v) ≤ 1 / 2 ^ E := by
      refine le_trans ?_ (pr_elect_wrong predicts votes (key x) (Function.update 0 i v))
      simp only [out, Law.pr_bind]
      refine Law.ex_mono _ fun batches => (Law.pr_pi_apply (readBit batches) v (· ≠ key x i v)).trans_le ?_
      simp only [readBit, Law.pr_map]
      refine Law.pr_mono _ fun b wrong right => wrong ?_
      simp only [right, trueValue_update, advice x hx, add_sub_cancel_right]
    have close := close_map_map out (fun y => y) fun _ => key x i
    rw [Law.map_id, Law.map_const] at close
    refine close.mono ((out.pr_mono fun y => Function.ne_iff.1).trans ((out.pr_exists_le_card_mul_const each).trans ?_))
    simp
  · have pos : 1 ≤ 2 ^ τ := Nat.two_pow_pos τ
    have card : Fintype.card (Str u) ≤ 2 ^ τ := by simpa using Nat.pow_le_pow_right two_pos hu
    generalize 2 ^ τ = T at *
    have : 1 ≤ T ^ 4 := Nat.pow_pos pos
    calc _ ≤ T * (T * (t * T ^ 3)) + T * ((s + 31) * T ^ 4 + T ^ 4) := by gcongr
      _ = _ := by ring

end NoisyXor.Parities
