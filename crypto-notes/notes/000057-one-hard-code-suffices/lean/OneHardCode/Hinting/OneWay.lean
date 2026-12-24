import OneHardCode.Hinting.Isolation
import OneHardCode.Hinting.Revealing

/-!
# A hidden key that knows a hard bit is hard to find

Encrypt a secret check string, times the hidden bit. Whoever finds the hidden key of a simulated ciphertext whose bit is one reads
the check string. If the bit is zero, nobody can. So a finder would distinguish the two kinds of input.

A search problem stays hard under conditioning. This is used to fix the number of active one-sided coordinates.

The paper (Section 13.12) makes this argument after it has added the remaining labels. Here it comes first, for any message and
table, and the labels are a message like any other.
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Fintype

variable {𝒦 Ω In T U X V L : Type} [Fintype 𝒦] [AddCommGroup In] [AddCommGroup T] [AddCommGroup U] [AddCommGroup V] [AddCommGroup L]
  [Module F2 L] {β : In → F2} {n q w z : ℕ} {ε δ : ℝ}

/-- Inputs that look alike have simulations that look alike, although the simulator has unlimited time. -/
theorem Oblivious.transfer {μ : In → Law T} {yes no : Law In} (h : Oblivious δ μ) (near : yes ∼[ε] no) :
    yes.bind μ ∼[δ + ε + δ] no.bind μ :=
  let ⟨E, linear, close⟩ := h
  ((Near.bind yes fun y _ => (close y).symm).trans (near_process near E (fun y e => e y) linear)).trans
    (.bind no fun y _ => close y)

/-- The simulator appends a uniform check string to every message if the hidden bit is one, and zero otherwise. -/
def withCheck (sim : Law (Run T U X (V × (𝒦 → F2)) L)) (read : U → F2) : Law (Run T U X V L) :=
  (unif (𝒦 → F2)).bind fun check => sim.map fun r => ⟨r.u, r.x, fun m => r.put ((m.1, read r.u • check), m.2)⟩

/-- **A finder is a distinguisher.** It accepts if the key that it finds decrypts the check string. -/
theorem pr_finds_key_le {D : Decrypt T U X F2 (V × (𝒦 → F2)) L} {read : U → F2} {sim : In → Law (Run T U X (V × (𝒦 → F2)) L)}
    (gates : Ands D z) (linear : Affine read) (valid : ∀ y, ∀ r ∈ (sim y).support, r.Valid D 0 ∧ read r.u = β y)
    (encrypts : Encrypts δ sim) {yes no : Law In} (near : yes ∼[ε] no) {f : U → V} (hf : Affine f) (Y : X → L)
    {finder : T → U × (X → F2)} (finds : Ands finder n) :
    ((withCheck (yes.bind sim) read).pr fun r => read r.u = 1 ∧ finder (r.ideal f Y) = (r.u, r.x)) ≤
      (1 / 2) ^ card 𝒦 + (no.pr fun y => β y = 1) + (card 𝒦 + (z + n) + 1) * (δ + ε + δ) := by
  classical
  let cipher (check : 𝒦 → F2) (y : In) : Law T := (sim y).map fun r => r.ideal (fun u => (f u, read u • check)) Y
  let accepts (inputs : Law In) (check : 𝒦 → F2) : ℝ :=
    (inputs.bind (cipher check)).pr fun t => (D (t, (finder t).1, (finder t).2, 0)).1.2 = check
  have found : ((withCheck (yes.bind sim) read).pr fun r => read r.u = 1 ∧ finder (r.ideal f Y) = (r.u, r.x)) ≤
      (unif _).ex (accepts yes) :=
    Law.ex_mono _ fun check => (yes.bind sim).pr_mono_support (always_bind fun y _ r mem ⟨one, right⟩ => by
      beta_reduce
      rw [show finder (r.ideal (fun u => (f u, read u • check)) Y) = (r.u, r.x) from right]
      simp only [Run.ideal, (valid y r mem).1.message, show read r.u = 1 from one, one_smul])
  have alike (check) : accepts yes check ≤ accepts no check + (card 𝒦 + (z + n) + 1) * (δ + ε + δ) := by
    have := (encrypts (fun u => (f u, read u • check)) Y (by affine)).transfer near _ _
      ((Ands.prod Finset.univ fun i => .affine fun o : (V × (𝒦 → F2)) × (X → L) => o.1.2 i + check i + 1).comp
        (finds.share (gates.pre fun p => (p.1, p.2.1, p.2.2, 0))))
    simp only [F2.prod_add_add_one, ite_eq_left_iff, zero_ne_one, imp_false, not_not, Finset.card_univ, zero_add, mul_one,
      Nat.cast_add] at this
    exact sub_le_iff_le_add'.1 (abs_le.1 this).2
  have blind : (unif _).ex (accepts no) ≤ (1 / 2) ^ card 𝒦 + no.pr fun y => β y = 1 := by
    refine (Law.ex_comm _ no _).trans_le
      (no.ex_le_add_pr (by positivity) (fun y => Law.ex_le_const _ fun _ => Law.pr_le_one _ _) fun y zero => ?_)
    refine (Law.ex_comm _ (sim y) _).trans_le ((sim y).ex_le_const_support fun r mem => ?_)
    change ((unif _).pr fun check => (D (r.ideal _ Y, (finder (r.ideal _ Y)).1, (finder (r.ideal _ Y)).2, 0)).1.2 = check) ≤ _
    simp only [Run.ideal, (valid y r mem).2, F2.ne_one_iff.1 zero, zero_smul]
    exact ((Law.pr_congr _ fun _ => eq_comm).trans (pr_unif_eq _)).trans_le (by simp)
  have total := found.trans (Law.ex_mono _ alike)
  rw [Law.ex_add, Law.ex_const] at total
  exact total.trans (add_le_add blind le_rfl)

/-- The active one-sided coordinates. -/
def active [Fintype X] (x : X → F2) : Finset X := Finset.univ.filter fun a => x a = 1

theorem exists_likely_weight [Fintype X] (ρ : Law Ω) (x : Ω → X → F2) (E : Ω → Prop) (hX : card X ≤ w) :
    ∃ weight, ρ.pr E / (w + 1) ≤ ρ.pr fun ω => (active (x ω)).card = weight ∧ E ω := by
  obtain ⟨j, likely⟩ := (unif _).exists_ex_le fun j : Fin (w + 1) => ρ.pr fun ω => (active (x ω)).card = j ∧ E ω
  refine ⟨j, le_trans ?_ likely⟩
  rw [ex_unif, card_fin, Nat.cast_succ]
  refine div_le_div_of_nonneg_right (le_trans (ρ.pr_mono fun ω holds => ?_) (ρ.pr_exists_le _)) (by positivity)
  exact ⟨⟨_, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans hX)⟩, rfl, holds⟩

/-- A distribution of ciphertexts whose hidden key is hard to find, whatever is encrypted. Exactly `weight` entries are active. -/
inductive Planted (V L : Type) [AddCommGroup V] [AddCommGroup L] [Module F2 L] (w z : ℕ) (ε : ℝ) : Prop
  | intro (T U X : Type) [AddCommGroup T] [Module F2 T] [Finite T] [AddCommGroup U] [Module F2 U] [Finite U] [Fintype X]
    (D : Decrypt T U X F2 V L) (ρ : Law (Run T U X V L)) (weight : ℕ) (sized : Sized D w z)
    (valid : ∀ r ∈ ρ.support, r.Valid D 0 ∧ (active r.x).card = weight)
    (hard : ∀ f Y n (finder : T → U × (X → F2)), Affine f → Ands finder n →
      (ρ.pr fun r => finder (r.ideal f Y) = (r.u, r.x)) ≤ (n + 1) * ε)

/-- Condition on the hidden bit being one, and on a likely number of active entries. -/
theorem Reveals.planted (h : Reveals (V × (𝒦 → F2)) L β 0 w z ε) (hard : HardBit β q ε) (pos : 0 < q) (rare : (1 / 2) ^ card 𝒦 ≤ ε)
    {loss : ℕ} (large : (w + 1) * q * ((card 𝒦 + z + 1) * (2 * z + 1) + 2) ≤ loss) : Planted V L w z (loss * ε) := by
  obtain ⟨T, U, X, D, read, sim, ⟨hU, hX, hT, gates⟩, reads, valid, encrypts⟩ := h
  obtain ⟨yes, no, near, often, never⟩ := hard
  have hε := near.nonneg
  have linear : Affine read := by cases reads; assumption
  let ρ := withCheck (yes.bind sim) read
  have one : 1 / q ≤ ρ.pr fun r => read r.u = 1 := by
    simp only [ρ, withCheck, Law.pr_bind, Law.pr_map]
    refine often.trans (Law.const_le_ex _ fun _ => yes.ex_mono fun y => (sim y).const_le_ex_support fun r mem => ?_)
    exact (Law.pure ()).pr_mono (E := fun _ => β y = 1) (E' := fun _ => read r.u = 1) fun _ => (valid y r mem).2.trans
  obtain ⟨weight, likely⟩ := exists_likely_weight ρ Run.x (fun r => read r.u = 1) hX
  replace likely := (div_le_div_of_nonneg_right one (by positivity)).trans likely
  have possible := lt_of_lt_of_le (by positivity) likely
  refine ⟨T, U, X, _, ρ.cond fun r => (active r.x).card = weight ∧ read r.u = 1, weight,
    ⟨hU, hX, hT, gates.post fun o => (o.1.1, o.2)⟩, fun r mem => ?valid, fun f Y n finder hf finds => ?hard⟩
  case valid =>
    obtain ⟨mem, fixed, -⟩ := (Law.mem_support_cond possible).1 mem
    refine ⟨always_bind (P := fun r : Run T U X V L => r.Valid _ 0)
      (fun check _ => always_map (always_bind fun y _ r mem => ?_)) r mem, fixed⟩
    obtain ⟨put, message, entries⟩ := (valid y r mem).1
    exact ⟨by dsimp only; affine, fun m => (congrArg Prod.fst (message ((m.1, read r.u • check), m.2)) :), fun m => entries _⟩
  case hard =>
    have found : (ρ.pr fun r => ((active r.x).card = weight ∧ read r.u = 1) ∧ finder (r.ideal f Y) = (r.u, r.x)) ≤ _ :=
      le_trans (ρ.pr_mono fun _ h => And.intro h.1.2 h.2) (pr_finds_key_le gates linear valid encrypts near hf Y finds)
    rw [Law.pr_cond possible]
    calc _ ≤ (n + 1) * (((card 𝒦 + z + 1) * (2 * z + 1) + 2) * ε) / (1 / q / (w + 1)) := by
          have : (0 : ℝ) ≤ n * (card 𝒦 + z) * (2 * z + 1) * ε + n * 2 * ε := by positivity
          exact div_le_div₀ (by positivity) (by linarith) (by positivity) likely
      _ = (n + 1) * (((w + 1) * q * ((card 𝒦 + z + 1) * (2 * z + 1) + 2) : ℕ) * ε) := by push_cast; field_simp
      _ ≤ _ := by gcongr

end OneHardCode.Hinting
