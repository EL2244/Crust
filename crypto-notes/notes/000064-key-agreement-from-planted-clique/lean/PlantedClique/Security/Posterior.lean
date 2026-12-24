import PlantedClique.Security.Given
import PlantedClique.Security.NearlyTame

/-!
# What the rounds reveal (Lemma 11.2)

Given all the rounds and the last secrets, the noisy copy of a party's first vector is still about as tame as noise. We
go backwards from its last vector, and reverse each of its rounds by Lemma 9.4(a). The rounds of the other party do not
touch its secret.

The paper's lemma bounds the law of the copy by sums of components. We conclude instead that it is nearly tame.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset Matrix

variable (L : Params) {X Y Ω : Type} {t : ℕ}

/-- A party draws a fresh secret `x`, and Eve sees `reveal x`. This is what she sees, with the noisy copy of `x`. -/
def withCopy (reveal : L.Secret t → Law X) : Law (X × (L.Dim t → ℝ)) :=
  (L.fresh t).bind fun x => (reveal x.1).map (·, x.2)

/-- Given what Eve sees of a secret, its noisy copy is about as tame as noise. -/
def LeavesTame (reveal : L.Secret t → Law X) : Prop := Given ((t + 1) / L.m ^ 59) L.AsTameAsNoise (L.withCopy reveal)

/-- A round and what comes `later`, in the reversed order. First the message is drawn from pure noise, then the new
secret and all that follows, and only at the end the copy of the speaker's old vector. -/
def backwards (B : L.Message (t + 1)) (later : L.Message t → L.Secret t → Law X) : Law (X × (L.Dim (t + 2) → ℝ)) :=
  (noise L.K _).bind fun G => (message L.K' L.ν G).bind fun Z => (L.withCopy (later Z)).bind fun new =>
    (L.oldCopy (shrink (L.scaled B)) (mat G) new.2).map (new.1, ·)

/-- By Lemma 9.4(a), the order hardly matters. -/
theorem close_backwards (ht : t + 2 ≤ L.R + 1) (B : L.Message (t + 1)) (later : L.Message t → L.Secret t → Law X) :
    Close (1 / L.m ^ 60) (L.withCopy fun x => (L.speak t B x).bind fun s => later s.1 s.2) (L.backwards B later) := by
  have few {i : ℕ} (le : i ≤ t + 2) : Fintype.card (L.Dim i) ≤ L.m ^ 2 := by simpa using L.n_pow_le (le.trans ht)
  have one_round := L.round_reverses (few le_rfl) (few (t + 1).le_succ) (few (t.le_add_right 2))
    ((opNorm_shrink_le (L.scaled B)).trans (by norm_num))
  -- Apply that lemma for each new vector, and go on with the later rounds.
  have close := Close.bind (L.fresh t) fun new =>
    (one_round (L.direction new.2)).bind_left fun r => (later r.1 new.1).map (·, r.2)
  -- On both sides, only the order of independent draws remains to be changed.
  refine (congrArg₂ (Close _) (Law.ext' fun F => ?_) (Law.ext' fun F => ?_)).mpr close
  · simp only [withCopy, fresh.eq_1 L (t + 2), speak, noise.eq_1 L.K (L.Dim (t + 2)), Law.ex_bind, Law.ex_map,
      Law.ex_prod, (noisyCopy L.K' _).ex_comm (L.fresh t), (noisyCopy L.K' _).ex_comm (L.tell _ _ _),
      (unif _).ex_comm (L.fresh t)]
  · simp only [backwards, withCopy, oldCopy, Law.ex_bind, Law.ex_map, Law.ex_prod, (L.fresh t).ex_comm,
      Law.ex_comm _ (later _ _), (noise L.K (L.Dim (t + 2))).ex_comm (message _ _ _)]

private theorem rare_lt_one : 1 / (L.m : ℝ) ^ 100 < 1 := by
  have : 2 * (1 / (L.m : ℝ) ^ 100) ≤ 1 := by crude
  linarith

namespace LeavesTame

variable {L} {reveal : L.Secret t → Law X}

/-- Eve may forget a part of what she sees. -/
theorem map (h : L.LeavesTame reveal) (f : X → Y) : L.LeavesTame fun x => (reveal x).map f := Given.map h f

/-- Whatever is drawn independently of the secret may be given to Eve. -/
theorem mix (π : Law Ω) {reveal : Ω → L.Secret t → Law X} (h : ∀ ω, L.LeavesTame (reveal ω)) :
    L.LeavesTame fun x => π.bind fun ω => reveal ω x :=
  (Given.mix π h).congr ((L.fresh t).bind_comm π fun x ω => (reveal ω x.1).map (·, x.2))

/-- A party's last secret is so short that it may be revealed entirely. -/
theorem last (short : t ≤ 1) (reveal : L.Secret t → X) : L.LeavesTame fun x => .pure (reveal x) := by
  have rare : ((unif (L.Secret t)).pr fun x => ¬ L.Modest (rowSum x)) ≤ 1 / L.m ^ 100 :=
    (L.pr_secret_not_modest (by omega)).trans (by crude)
  have known := Given.mix_of_rare _ rare L.rare_lt_one fun x modest =>
    .const (reveal x) ((not_not.1 modest).asTameAsNoise short)
  refine known.mono ?_
  have := L.one_le_m
  rw [add_zero]
  gcongr <;> simp

/-- The speaker of a round reveals its message, and then whatever leaves its new secret tame. -/
theorem speak (ht : t + 2 ≤ L.R + 1) (B : L.Message (t + 1)) {later : L.Message t → L.Secret t → Law X}
    (h : ∀ Z, L.LeavesTame (later Z)) : L.LeavesTame fun x => (L.speak t B x).bind fun s => later s.1 s.2 := by
  -- In the reversed order, the noise `G` behind the message comes first. Its norm is almost never large.
  have rare : ((noise L.K (L.Dim t × L.Dim (t + 1))).pr fun G => L.ν * √(L.n ^ (t + 1) : ℕ) < (mat G).opNorm)
      ≤ 1 / L.m ^ 100 :=
    (L.pr_noise_opNorm_gt around_noise (by norm_num) (by simpa using Nat.pow_le_pow_right L.n_pos t.le_succ)
      (by simp)).trans (by crude)
  -- Fix `G` and the message `Z`. What comes later leaves the new vector as tame as noise, and hence the old one.
  have reversed : Given (1 / L.m ^ 100 + (t + 1) / L.m ^ 59) L.AsTameAsNoise (L.backwards B later) :=
    .mix_of_rare _ rare L.rare_lt_one fun G short => .mix _ fun Z =>
      Given.bind (h Z) _ fun _ new => new.oldCopy ht (opNorm_shrink_le _) (not_lt.1 short)
  -- Go back to the true order, and add up the errors.
  refine (reversed.of_close (L.close_backwards ht B later)).mono ?_
  have errors : 1 / (L.m : ℝ) ^ 60 + 1 / L.m ^ 100 ≤ 2 * (1 / L.m ^ 59) := by crude
  simp only [Nat.cast_add, Nat.cast_ofNat, add_div, div_eq_mul_one_div (2 : ℝ)]
  linarith

end LeavesTame

/-- **Lemma 11.2,** in terms of tame laws. The remaining rounds and the last state leave both secrets tame: the secret
`x` of the next speaker, and the secret `y` of the listener. -/
theorem rounds_leave_tame (ht : t ≤ L.R) (B : L.Message t) :
    (∀ y, L.LeavesTame fun x => takeTurns L.speak t (B, x, y)) ∧
      ∀ x, L.LeavesTame fun y => takeTurns L.speak t (B, x, y) := by
  induction t with
  | zero => exact ⟨fun _ => .last le_rfl _, fun _ => .last zero_le_one _⟩
  | succ t ih =>
    have later := ih (by omega)
    let prepend (Z : L.Message t) (r : Turns L.Message t × State L.Message L.Secret 0) :
      Turns L.Message (t + 1) × State L.Message L.Secret 0 := ((Z, r.1), r.2)
    -- The speaker goes on as the listener, with a new secret.
    have speaker (y) := LeavesTame.speak (Nat.succ_le_succ ht) B fun Z => ((later Z).2 y).map (prepend Z)
    -- The listener goes on as the speaker, with a secret that the round has not touched.
    have listener (x) := LeavesTame.mix (L.speak t B x) fun s => ((later s.1).1 s.2).map (prepend s.1)
    simp only [takeTurns_succ]
    exact ⟨speaker, listener⟩

end PlantedClique.Params
