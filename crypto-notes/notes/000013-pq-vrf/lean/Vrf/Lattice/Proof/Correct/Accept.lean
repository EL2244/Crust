import Vrf.Lattice.Proof.Correct.Body
import Vrf.Lattice.Proof.Correct.Walk
import Vrf.Lattice.Proof.Bytes.Main
import Vrf.Math.SteadyLaws
/-! Each proof that Prove returns is accepted with the output of Evaluate. -/
noncomputable section
namespace Vrf.Lattice.Coding
open Classical Common Vrf.Math

section At
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {g : (x : Q) → R x}
/-- Each result that can occur at the functions `g` meets `p`. -/
def At (g : (x : Q) → R x) (a : Prog Q R α) (p : α → Prop) : Prop := ∀ r ∈ (fixed g a).support, p r
theorem At.pure {a : α} {p : α → Prop} (h : p a) : At g (pure a) p := fun _ hr => by rwa [(PMF.mem_support_pure_iff _ _).1 hr]
theorem At.bind {a : Prog Q R α} {f : α → Prog Q R β} {p q} (h : At g a p) (hf : ∀ r, p r → At g (f r) q) : At g (a >>= f) q :=
  fun r hr => by
    rw [fx_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨y, h1, h2⟩ := hr; exact hf y (h y h1) r h2
theorem At.map {a : Prog Q R α} {f : α → β} {p : β → Prop} (h : At g a fun r => p (f r)) : At g (f <$> a) p :=
  h.bind fun _ => .pure
theorem At.mono {a : Prog Q R α} {p q : α → Prop} (h : At g a p) (hq : ∀ r, p r → q r) : At g a q := fun r hr => hq r (h r hr)
theorem At.true (a : Prog Q R α) : At g a fun _ => True := fun _ _ => trivial
theorem At.each {n : ℕ} {f : Fin n → Prog Q R α} {p : α → Prop} (h : ∀ i, At g (f i) p) : At g (each n f) fun v => ∀ i, p (v i) := by
  induction n with
  | zero => exact .pure fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a ha => (ih fun i => h i.succ).bind fun v hv => .pure (Fin.cases ha hv)
theorem At.serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → At g (h x s) fun r => I r.2)
    (a : Prog Q' R' α) {s : σ} (hs : I s) : At g (a.serve h s) fun r => I r.2 := by
  induction a generalizing s with
  | ret a => exact .pure hs
  | draw p f ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b hs r hb
  | ask x f ih => exact (hh x s hs).bind fun r hr => ih r.1 hr
theorem At.never {a : Prog Q R Prop} (h : At g a Not) : fixed g a = PMF.pure False := by
  have : (fixed g a).support = {False} := (Set.Nonempty.subset_singleton_iff (PMF.support_nonempty _)).1 fun r hr => eq_false (h r hr)
  ext r
  by_cases e : r = False
  · rw [e, (PMF.apply_eq_one_iff _ _).2 this, PMF.pure_apply_self]
  · rw [(PMF.apply_eq_zero_iff _ _).2 (by simpa [this] using e), PMF.pure_apply_of_ne _ _ e]
end At

variable {P : Params} {g : Bytes → P.Stream} {rule : Rule} {x : Input} {rnd : Seed}
theorem at_untilBody {f : ℕ → Hashing P (Verdict P)} {p : Bytes → Prop} (h : ∀ a, At g (f a) fun v => ∀ b ∈ v.body, p b) (l : List ℕ) :
    At g (untilBody f l) fun r => ∀ b ∈ r.1, p b := by
  induction l with
  | nil => exact .pure (by simp)
  | cons a l ih =>
    refine (h a).bind fun v hv => ?_
    split_ifs
    exacts [.pure hv, .map ih]
/-- The body encodes a bounded state whose c is congruent to its own challenge. -/
def Answers (g : Bytes → P.Stream) (k : SecretKey P) (x : Input) (b : Vec P.n6) (claim body : Bytes) : Prop :=
  ∃ y : State P, Bounded y ∧ y.encode k.K = some body ∧
    ∀ j, y.1 j % 2 = challenge (g (hashIn P k.pk x 1 (y.message k.K k.K7 b claim))) j
variable (same : SameMessage) (hP : P.Sized)
include same hP
theorem at_attempt (seed : Seed) {b : Vec P.n6} {claim : Bytes} (hc : claimOf P (dot P b (keyAt g seed).S.k) = some claim) (a : ℕ) :
    At g (attempt rule (keyAt g seed) x rnd b claim a) fun v => ∀ body ∈ v.body, Answers g (keyAt g seed) x b claim body := by
  obtain ⟨n, h1, h2, rfl, h3⟩ := claimOf_some hc
  refine At.pure (g := g) (a := judge _ _ _ _ (walk _ _ _ _ _)) fun body hb => ?_
  generalize hw : walk _ _ _ _ _ = w at hb
  cases w with
  | none => cases hb
  | some y' =>
    simp only [judge] at hb
    split_ifs at hb with hB hG
    · obtain ⟨γ, rfl, e, hγ⟩ := walkEnd _ _ _ _ _ _ _ hw
      refine ⟨_, hB, hb, fun j => ?_⟩
      have m : (moved (keyAt g seed).S γ _).message (keyAt g seed).K (keyAt g seed).K7 b (prefixClaim P (dot P b (keyAt g seed).S.k) n) =
          State.message _ (keyAt g seed).K (keyAt g seed).K7 b (prefixClaim P (dot P b (keyAt g seed).S.k) n) :=
        (same P _ _ _ γ _ b n hP (Secrets.draw_small P _) (fun j => ⟨even_two_mul _, (hγ j).1⟩) h1 h2 h3 hG).2
      rw [m, e]
      obtain ⟨h4, h5⟩ := hγ j
      generalize hc : challenge _ j = c at h5 ⊢
      have : c = 0 ∨ c = 1 := hc ▸ challenge_bit _ j
      show (2 * _ + γ j) % 2 = c
      rw [abs_le] at h4; omega
    all_goals cases hb
omit same in
theorem at_verify (seed : Seed) {claim body : Bytes} {b : Vec P.n6} (hb : b = inputVec P (g (hashIn P (keyAt g seed).pk x 0 [])))
    (hc : claimOf P (dot P b (keyAt g seed).S.k) = some claim) (h : Answers g (keyAt g seed) x b claim body) :
    At g (verify P (keyAt g seed).pk x (body ++ claim))
      (· = some (output (g (hashIn P (keyAt g seed).pk x 2 (digits P (dot P b (keyAt g seed).S.k)))))) := by
  obtain ⟨y, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := decodes P _ y body hP h1 h2
  have e1 : Head.read P (sharedAt g) (keyAt g seed).pk = (keyAt g seed).K := Head.read_make hP.q_pos _ _ _
  have e2 : Binding.read P (g (xofIn P 2 ((keyAt g seed).pk.take (P.offset 6)))) (keyAt g seed).pk = (keyAt g seed).K7 := by
    rw [show (keyAt g seed).pk.take (P.offset 6) = (keyAt g seed).K.bytes from take_keyBytes ..]
    exact Binding.read_make hP.q_pos _ _ _
  have ok : KeyOk P (keyAt g seed).pk := keyOk_make hP.q_pos _ _ _
  have e3 : digits P (centres P claim) = digits P (dot P b (keyAt g seed).S.k) := by
    obtain ⟨n, -, hn, rfl, h⟩ := claimOf_some hc
    exact digits_prefixClaim hP (dot_range _ _) hn h
  generalize keyAt g seed = k at *
  unfold verify At
  simp only [List.take_left' h4, List.drop_left' h4]
  rw [if_pos ⟨ok, claimOf_ok hP.value.2.1 hc⟩, fixed_shared_bind, e1, h5]
  simp only [if_true, xof, hash, fx_bind, fx_call, PMF.pure_bind, e2, ← hb]
  rw [if_pos (by exact h3), ← e3]
  exact At.pure (g := g) rfl
theorem at_fails (seed : Seed) :
    At g ((scheme P rule).fails false (keyAt g seed).pk (keyAt g seed, keyAt g seed) x rnd) Not := by
  refine At.bind (p := (· = some (output (g (hashIn P (keyAt g seed).pk x 2
    (digits P (dot P (inputVec P (g (hashIn P (keyAt g seed).pk x 0 []))) (keyAt g seed).S.k))))))) (At.pure (g := g) rfl) ?_
  rintro _ rfl
  refine At.bind (p := fun r => ∀ pf ∈ r.1.1, ∃ claim body, pf = body ++ claim ∧ 
    claimOf P (dot P (inputVec P (g (hashIn P (keyAt g seed).pk x 0 []))) (keyAt g seed).S.k) = some claim ∧
    Answers g (keyAt g seed) x (inputVec P (g (hashIn P (keyAt g seed).pk x 0 []))) claim body) (.map ?_) ?_
  · refine At.bind (p := (· = g (hashIn P (keyAt g seed).pk x 0 []))) (At.pure (g := g) rfl) ?_
    rintro _ rfl
    dsimp only
    split
    · exact .pure (by simp)
    · rename_i claim hc
      refine (at_untilBody (at_attempt same hP seed hc) _).bind fun r hr => .pure fun pf hpf => ?_
      obtain ⟨body, h, rfl⟩ := Option.mem_map.1 hpf
      exact ⟨claim, body, rfl, hc, hr body h⟩
  · rintro ⟨⟨_ | pf, _⟩, _⟩ h
    · exact .pure Bool.false_ne_true
    · obtain ⟨claim, body, rfl, hc, h⟩ := h pf rfl
      exact .map ((at_verify hP seed rfl hc h).mono fun r hr => by simp [hr])

omit hP
theorem correct_of : Correct := fun P rule g seed x rnd hP => by
  rw [fixed_expandSeed_bind]; exact (at_fails same hP seed).never
theorem noFalseProof_of : NoFalseProof := fun P rule n A hP => by
  refine le_antisymm ((steady_random _).one fun g => ?_) ENNReal.toReal_nonneg
  let I (s : ((scheme P rule).system ((scheme P rule).lasting n true)).State) : Prop :=
    ∀ i, ∃ seed, s.1 i = (keyAt g seed).pk ∧ s.2.1 i = (keyAt g seed, keyAt g seed)
  rw [Env.Pr, Env.law_fixed, At.never]
  · simp
  have key : At g (scheme P rule).keygen fun r => ∃ seed, r = ((keyAt g seed).pk, keyAt g seed) :=
    (At.true (sample (unif Seed))).bind fun seed _ r hr => by
      rw [fixed_expandSeed_bind] at hr; exact ⟨seed, (PMF.mem_support_pure_iff _ _).1 hr⟩
  refine At.bind (p := fun y => I y.2) (.map (.map ((At.each fun _ => key).mono fun v hv i => ?_))) fun y hy => ?_
  · obtain ⟨seed, h⟩ := hv i
    exact ⟨seed, congrArg Prod.fst h, congrArg (fun r : Bytes × SecretKey P => (r.2, r.2)) h⟩
  refine (At.serve (I := I) ?_ _ hy).bind fun r hr => ?_
  · rintro (x | e | (⟨i, x, a⟩ | i) | p) s hs
    · exact .map ((At.true _).mono fun _ _ => hs)
    · exact .map ((At.true _).mono fun _ _ => hs)
    · refine .map (.map (.map ((At.true _).mono fun _ _ => ?_)))
      simpa [I] using hs
    · exact .map (.pure hs)
    · exact p.elim
  · obtain ⟨seed, h1, h2⟩ := hr r.1.1
    show At g ((scheme P rule).fails false (r.2.1 r.1.1) (r.2.2.1 r.1.1) _ _) _
    rw [h1, h2]; exact at_fails same hP seed
end Vrf.Lattice.Coding
