import Games.N000012.Registers
import Games.Layer.Monad
import Games.Layer.Rolls
import Games.Layer.Once
/-! Note 000012 (hash signers): a game for many keys, with calls that return keys, signatures and hash values, contains EUF-CMA against classical
and quantum forgers. Each message names its key, which makes EUF-CMA of one scheme the game for all keys. -/
open Sylvanite Sylvanite.Quantum ENNReal Finset Classical HashSigs Games.N000012.Registers BigOperators
open HashSigs.QuantumForgery (Hs prob nq nc)
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012
variable {Q T U K O M S Y A α : Type} {R : Q → Type} [Fintype Q] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [Fintype T] [Nonempty T] [Fintype U] [Nonempty K] {G : Reg Q}

/-- A scheme given by functions of the oracle `f`. The secret is a uniform `t`, and the signer takes an option `o`. -/
structure Functions (R : Q → Type) (T U K O M S : Type) where
  pub : (∀ q, R q) → T → U → K
  sign : (∀ q, R q) → T → O → M → Option S
  ok : (∀ q, R q) → (U → K) → M → S → Prop

/-- The algorithms of `X` compute these functions, and the signer draws its option from `μ`. -/
structure Functions.Computes (F : Functions R T U K O M S) (μ : PMF O) (X : Scheme Q R M (U → K) T (Option S)) : Prop where
  keygen : ∀ f, X.keygen.eval f = (PMF.uniformOfFintype T).map fun t => (F.pub f t, t)
  sign : ∀ f t m, (X.sign (F.pub f t) t m).eval f = μ.map fun o => F.sign f t o m
  verify : ∀ f pk m s, (X.verify pk m s).eval f = PMF.pure (decide (∃ σ ∈ s, F.ok f pk m σ))

/-- Such algorithms exist, and they roll dice if dice can draw the option. -/
theorem Functions.exists_computes (F : Functions R T U K O M S) {μ : PMF O} (h : Rolled μ) : ∃ X, F.Computes μ X ∧ X.Rolls := by
  let all : Comp Q R (∀ q, R q) := readAll Comp.ask univ.toList
  have e (f) : all.eval f = PMF.pure f := by
    obtain ⟨f', e, h⟩ := eval_readAll f univ.toList
    exact e.trans (congrArg _ (funext fun q => h q (by simp)))
  have r (l) : Rolls (readAll Comp.ask l : Comp Q R _) := by
    induction l with
    | nil => exact .pure _
    | cons q l ih => exact .query q fun _ => ih.bind fun _ => .pure _
  refine ⟨⟨all.bind fun f => .sample (PMF.uniformOfFintype T) fun t => .pure (F.pub f t, t), fun _ t m => all.bind fun f => .sample μ fun o =>
    .pure (F.sign f t o m), fun pk m s => all.bind fun f => .pure (decide (∃ σ ∈ s, F.ok f pk m σ))⟩, ⟨?_, ?_, ?_⟩,
    (r _).bind fun _ => .sample (.unif _) fun _ => .pure _, fun _ _ _ => (r _).bind fun _ => .sample h fun _ => .pure _,
    fun _ _ _ => (r _).bind fun _ => .pure _⟩ <;> intros <;> simp only [eval_bind, e, PMF.pure_bind] <;> rfl

/-- The calls `Y` of a game for many keys, with answers `A`: how to ask for a value of the hash, a key or a signature, and how to read the answer.
`msg` names the message of a signing call. -/
structure Calls (R : Q → Type) (U K O M S Y A : Type) where
  hash : Q → Y
  value : ∀ q, A → R q
  key : U → Y
  pub : A → K
  sign : O → M → Y
  sig : A → Option S
  msg : Y → Option M
  msg_hash : ∀ q, msg (hash q) = none
  msg_key : ∀ u, msg (key u) = none
  msg_sign : ∀ o m, msg (sign o m) = some m

variable (C : Calls R U K O M S Y A) (F : Functions R T U K O M S) (μ : PMF O)

/-- The answers `g` are those of the scheme for the oracle `f` and the secret `t`. -/
structure Calls.Serves (g : Y → A) (f : ∀ q, R q) (t : T) : Prop where
  hash : ∀ q, C.value q (g (C.hash q)) = f q
  key : ∀ u, C.pub (g (C.key u)) = F.pub f t u
  sign : ∀ o m, C.sig (g (C.sign o m)) = F.sign f t o m

/-- A quantum forger in the model of note 000005, and its meaning. -/
abbrev QuantumForger (R : Q → Type) (G : Reg Q) (PK M S : Type) := PK → Prog R G (Q ⊕ M) (SumR R fun _ => S) (M × S)
def meaning {PK S} (B : QuantumForger R G PK M S) : Forger Q R M PK S := fun pk => den (fun q => Comp.ask (R := SumR R fun _ => S) (.inl q)) (B pk)

/-- Each call of a standard forger as a call of the game. -/
def Calls.pass : ∀ x : Op R G ⊕ Q ⊕ M, Prog R G Y (fun _ => A) (SumR OpR (SumR R fun _ => Option S) x)
  | .inl x => .query (.inl x) .pure
  | .inr (.inl q) => .query (.inr (C.hash q)) fun a => .pure (C.value q a)
  | .inr (.inr m) => .sample μ fun o => .query (.inr (C.sign o m)) fun a => .pure (C.sig a)

/-- The forger asks for all keys and then runs. -/
def Calls.plays (B : QuantumForger R G (U → K) M (Option S)) : Prog R G Y (fun _ => A) (M × Option S) :=
  (readAll (fun u => .query (.inr (C.key u)) fun a => .pure (C.pub a)) univ.toList).bind fun pk => (B pk).subst (C.pass μ)

/-- The signed messages in a record. -/
def Calls.signed (θ : Hs Y A) : List M := θ.filterMap fun e => C.msg e.1

variable {C F μ} {X : Scheme Q R M (U → K) T (Option S)} (hX : F.Computes μ X) {g : Y → A} {f : ∀ q, R q} {t : T} (h : C.Serves F g f t)
include h

theorem run_keys (l : List U) (ψ : Ket G.W) (θ) : ∃ pk θ', (readAll (fun u => (.query (.inr (C.key u)) fun a => .pure (C.pub a) : Prog R G Y (fun _ => A) K)) l).run
    (served f g) (ψ, θ) = PMF.pure (pk, ψ, θ') ∧ (∀ u ∈ l, pk u = F.pub f t u) ∧ C.signed θ' = C.signed θ ∧
      θ ⊆ θ' ∧ ∀ u ∈ l, asked θ' (C.key u) := by
  induction l generalizing θ with
  | nil => exact ⟨_, _, rfl, nofun, rfl, fun _ => id, nofun⟩
  | cons u l ih =>
    obtain ⟨pk, θ', e, a, b, c, d⟩ := ih ((C.key u, g (C.key u)) :: θ)
    refine ⟨Function.update pk u (C.pub (g (C.key u))), θ', ?_, fun x hx => ?_, by simpa [Calls.signed, C.msg_key] using b,
      fun _ m => c (.tail _ m), List.forall_mem_cons.2 ⟨⟨_, c (.head _)⟩, d⟩⟩
    · refine (PMF.pure_bind ..).trans ((run_bind _ (readAll _ l) _ _).trans ?_)
      rw [e, PMF.pure_bind]; rfl
    · by_cases c : x = u
      · subst c; simp [h.key]
      · rw [Function.update_of_ne c]; exact a x (by simpa [c] using hx)

include hX in
theorem run_pass (c : Prog R G (Q ⊕ M) (SumR R fun _ => Option S) α) (ψ l θ) (e : C.signed θ = l.map Prod.fst) :
    (((c.sim (step fun q => Comp.ask (R := SumR R fun _ => Option S) (.inl q)) ψ).sim (X.signer (F.pub f t) t) l).eval f).map
      (fun o => (o.1.1, o.2.map Prod.fst)) = ((c.subst (C.pass μ)).run (served f g) (ψ, θ)).map fun o => (o.1, C.signed o.2.2) := by
  induction c generalizing ψ l θ with
  | pure a => simp [Comp.sim, Comp.eval, Comp.subst, Comp.run, PMF.pure_map, e]
  | sample p k ih => simp only [Comp.sim, Comp.eval, Comp.subst, Comp.run, PMF.map_bind, ih _ _ _ _ e]
  | query x k ih =>
    obtain (I | j) | q | m := x
    · change PMF.map _ (PMF.bind _ _) = PMF.map _ (PMF.bind (PMF.map _ _) _)
      simp only [PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun o => ih _ _ _ _ e)
    · have all (L : List Q) : ∃ f', ((readAll (fun q => Comp.ask (R := SumR R fun _ : M => Option S) (.inl q)) L).sim
          (X.signer (F.pub f t) t) l).eval f = PMF.pure (f', l) ∧ ∀ q ∈ L, f' q = f q := by
        induction L with
        | nil => exact ⟨_, rfl, nofun⟩
        | cons q L ih =>
          obtain ⟨f', e, h⟩ := ih
          refine ⟨Function.update f' q (f q), ?_, fun x hx => ?_⟩
          · change (Comp.sim _ (Comp.bind (readAll _ L) fun H => .pure (Function.update H q (f q))) l).eval f = _
            rw [sim_bind, eval_bind, e, PMF.pure_bind]; rfl
          · by_cases c : x = q
            · subst c; simp
            · rw [Function.update_of_ne c]; exact h x (by simpa [c] using hx)
      obtain ⟨f', e', h'⟩ := all G.D.toList
      change PMF.map _ (Comp.eval _ (Comp.sim _ (Comp.bind (Comp.bind _ _) _) l)) = PMF.map _ (PMF.bind (PMF.pure _) _)
      rw [bind_assoc, sim_bind, eval_bind, e', PMF.pure_bind, PMF.pure_bind, show j.σ f = j.σ f' from Equiv.ext fun w => j.reads _ _ w fun x hx =>
        (h' x (Finset.mem_toList.2 (j.dom w x hx))).symm]
      exact ih _ _ _ _ e
    · refine (ih (f q) ψ l ((C.hash q, g (C.hash q)) :: θ) (by simpa [Calls.signed, C.msg_hash] using e)).trans ?_
      rw [← h.hash q]; simp only [Comp.subst, Calls.pass, Comp.bind, Comp.run, served, PMF.pure_bind]
    · change PMF.map _ (Comp.eval _ (Comp.bind (Comp.bind _ _) _)) = PMF.map _ (PMF.bind _ _)
      rw [bind_assoc, eval_bind, hX.sign, PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine congrArg _ (funext fun o => (ih _ ψ ((m, _) :: l) ((C.sign o m, g (C.sign o m)) :: θ) (by simpa [Calls.signed, C.msg_sign] using e)).trans ?_)
      simp only [← h.sign o m, Comp.bind, Comp.run, served, PMF.pure_bind]

omit h
include hX in
/-- EUF-CMA under the random oracle is the chance of a fresh and valid output in the game, over uniform functions and secrets. -/
theorem euf_plays {g : (∀ q, R q) × T → Y → A} (h : ∀ ω, C.Serves F (g ω) ω.1 ω.2) (B : QuantumForger R G (U → K) M (Option S)) :
    rom (unif R) (X.euf (meaning B)) true = Ex (PMF.uniformOfFintype ((∀ q, R q) × T)) fun ω =>
      Ex ((C.plays μ B).run (served ω.1 (g ω)) (G.init, [])) fun o =>
        if o.1.1 ∉ C.signed o.2.2 ∧ ∃ σ ∈ o.1.2, F.ok ω.1 (F.pub ω.1 ω.2) o.1.1 σ then 1 else 0 := by
  rw [rom_eq_table, table_unif, true_eq_Ex, ← PMF.bind_pure (PMF.uniformOfFintype (_ × T)), unif_prod]
  simp only [Ex_bind, Ex_pure, Scheme.euf, Scheme.forge, eval_bind, hX.keygen, Ex_map, hX.verify, Comp.eval]
  congr; funext f; congr; funext t
  obtain ⟨pk, θ, e, a, b, -⟩ := run_keys (G := G) (h (f, t)) univ.toList G.init []
  obtain rfl : pk = F.pub f t := funext fun u => a u (by simp)
  have := congrArg (Ex · fun o : (M × Option S) × List M => if o.1.1 ∉ o.2 ∧ ∃ σ ∈ o.1.2, F.ok f (F.pub f t) o.1.1 σ then 1 else 0)
    (run_pass hX (h (f, t)) (B (F.pub f t)) G.init [] θ b)
  rw [Calls.plays, run_bind, e, PMF.pure_bind]
  simp only [Ex_map] at this
  rw [← this]
  change Ex (Comp.eval _ (Comp.sim _ (Comp.bind _ _) _)) _ = _
  simp [sim_bind, eval_bind, Ex_bind, Comp.sim, Comp.eval, Ex_pure]

omit hX in
theorem record_grows (f : ∀ q, R q) (g : Y → A) (c : Prog R G Y (fun _ => A) α) (s) : ∀ o ∈ (c.run (served f g) s).support, s.2 ⊆ o.2.2 := by
  induction c generalizing s with
  | pure a => intro o h; obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact fun _ => id
  | sample p k ih => intro o h; obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b s o h
  | query x k ih =>
    intro o h; obtain ⟨u, m, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    refine List.Subset.trans ?_ (ih _ _ o h)
    obtain (I | j) | y := x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact fun _ => id
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact fun _ => id
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact List.subset_cons_self ..

omit hX in
theorem keys_asked {g f t} (h : C.Serves F g f t) (B : QuantumForger R G (U → K) M (Option S)) :
    ∀ o ∈ ((C.plays μ B).run (served f g) (G.init, [])).support, ∀ u, asked o.2.2 (C.key u) := fun o m u => by
  obtain ⟨pk, θ, e, -, -, -, b⟩ := run_keys (G := G) h univ.toList G.init []
  rw [Calls.plays, run_bind, e, PMF.pure_bind] at m
  exact (b u (by simp)).imp fun _ x => record_grows _ _ _ _ o m x

/-- The calls that `plays` makes. -/
def Calls.Made (C : Calls R U K O M S Y A) (y : Y) : Prop := (∃ q, y = C.hash q) ∨ (∃ u, y = C.key u) ∨ ∃ o m, y = C.sign o m

theorem cost_plays (a : ℕ) (w : Y → ℕ) (v : Q ⊕ M → ℕ) (h₁ : ∀ q, w (C.hash q) ≤ v (.inl q)) (h₂ : ∀ u, w (C.key u) = 0)
    (h₃ : ∀ o m, w (C.sign o m) ≤ v (.inr m)) {B : QuantumForger R G (U → K) M (Option S)} {n} (hB : ∀ pk, (B pk).Cost (weight a v) n) :
    (C.plays μ B).Cost (weight a w) n := by
  have keys (l) : (readAll (fun u => (.query (.inr (C.key u)) fun a => .pure (C.pub a) : Prog R G Y (fun _ => A) K)) l).Cost (weight a w) 0 := by
    induction l with
    | nil => exact .pure _ _
    | cons u l ih => exact cost_query.2 ⟨(h₂ u).le, fun _ => by rw [Nat.zero_sub]; exact (cost_map ..).2 ih⟩
  rw [← zero_add n]
  refine cost_bind (keys _) fun pk => cost_subst (fun x => ?_) (hB pk)
  obtain (I | j) | q | m := x
  exacts [cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨h₁ q, fun _ => .pure _ _⟩,
    .sample _ _ _ fun o => cost_query.2 ⟨h₃ o m, fun _ => .pure _ _⟩]

include hX in
/-- A forger with `q` quantum queries, `c` classical ones and `s` signing queries gives an attacker of the note with the same counts that wins at
least as often, if a valid signature on a fresh message wins after calls for all keys, at most `s` signatures and no other calls. -/
theorem contains [Nonempty Q] {Ω Z : Type} [Fintype Ω] (e : (∀ q, R q) × T ≃ Ω) {g : Ω → Y → A} (h : ∀ ω, C.Serves F (g (e ω)) ω.1 ω.2) (s₀ : S)
    (ev : Y → Prop) (e₁ : ∀ u, ¬ ev (C.key u)) (e₂ : ∀ o m, ¬ ev (C.sign o m)) (out : M × S → Z) (Win : Ω → Z → Hs Y A → Prop) {q c s : ℕ}
    (win : ∀ ω o θ, F.ok ω.1 (F.pub ω.1 ω.2) o.1 o.2 → o.1 ∉ C.signed θ → (C.signed θ).length ≤ s → (∀ x ∈ θ, C.Made x.1) →
      (∀ u, asked θ (C.key u)) → Win (e ω) (out o) θ)
    (B : QuantumForger R G (U → K) M (Option S)) (hq : ∀ pk, (B pk).Cost (weight 1 fun _ => 0) q)
    (hc : ∀ pk, (B pk).Cost (weight 0 hashes) c) (hs : ∀ pk, (B pk).Cost (weight 0 signs) s) :
    ∃ (p : QuantumForgery.Prog (reg C.hash C.value G) Z) (ψ : _), ‖ψ‖ = 1 ∧ nq p q ∧ nc ev p c ∧
      (rom (unif R) (X.euf (meaning B)) true).toReal ≤ 𝔼 ω, prob (fun _ => g ω) (Win ω) p [] ψ := by
  let P := (C.plays μ B).bind fun o => .pure (out (o.1, o.2.getD s₀))
  obtain ⟨d, hd, le⟩ := exists_fix_seen (PMF.uniformOfFintype ((∀ q, R q) × T)) (fun _ => ()) (fun ω => served ω.1 (g (e ω))) (fun _ => (G.init, []))
    (g := fun ω (o : Z × _) => if ∃ y, out y = o.1 ∧ y.1 ∉ C.signed o.2.2 ∧ F.ok ω.1 (F.pub ω.1 ω.2) y.1 y.2 ∧ ∀ u, asked o.2.2 (C.key u) then 1 else 0)
    (fun _ _ => by split <;> simp) fun _ => P
  have cost (a w v h₁ h₂ h₃ n) (hB : ∀ pk, (B pk).Cost (weight a v) n) : P.Cost (weight a w) n :=
    (cost_map ..).2 (cost_plays a w v h₁ h₂ h₃ hB)
  have n := counts C.hash C.value ev (hd ()) (cost 1 _ _ (by simp) (by simp) (by simp) _ hq)
    (cost 0 _ _ (fun _ => by split <;> simp [hashes]) (by simp [e₁]) (by simp [e₂]) _ hc)
  refine ⟨_, put _ _ none G.init.1, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [norm_put, G.init.2, one_pow]), n.1, n.2, ?_⟩
  have a := (hd ()).cost (cost 0 (fun y => (C.msg y).isSome.toNat) _ (by simp [C.msg_hash]) (by simp [C.msg_key]) (by simp [C.msg_sign, signs]) _ hs)
  have b := (hd ()).cost (cost 0 (fun y => if C.Made y then 0 else 1) (fun _ => 0) (by simp [Calls.Made]) (by simp [Calls.Made])
    (fun o m => (if_pos (.inr (.inr ⟨o, m, rfl⟩))).le) 0 fun pk => cost_le (by rintro ((_ | _) | _) <;> rfl) (cost_zero _))
  rw [← Fintype.expect_equiv e _ _ fun _ => rfl]
  refine toReal_le_of_le_ofReal (expect_nonneg fun _ _ => QuantumForgery.prob_nonneg ..) ((euf_plays hX h B).trans_le (le_trans ?_ (le.trans ?_)))
  · refine ENNReal.tsum_le_tsum fun ω => mul_le_mul_right ?_ _
    simp only [P, run_bind, Ex_bind, Comp.run, Ex_pure]
    refine ENNReal.tsum_le_tsum fun o => ?_
    by_cases m : o ∈ ((C.plays μ B).run (served ω.1 (g (e ω))) (G.init, [])).support
    · refine mul_le_mul_right ?_ _
      beta_reduce; split
      · rename_i w; obtain ⟨w, σ, e, ok⟩ := w
        exact (if_pos ⟨_, rfl, w, by rwa [show o.1.2 = some σ from e], keys_asked (h ω) B o m⟩).ge
      · exact zero_le
    · simp [(PMF.apply_eq_zero_iff ..).2 m]
  · rw [expect_eq_sum_div_card, card_univ, ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos),
      ofReal_sum_of_nonneg fun _ _ => QuantumForgery.prob_nonneg .., Ex, tsum_fintype, div_eq_mul_inv, sum_mul]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_comm, prob_eq _ _ (h ω).hash _ (hd ()), PMF.uniformOfFintype_apply, ofReal_natCast]
    refine mul_le_mul_left (ENNReal.tsum_le_tsum fun o => ?_) _
    by_cases m : o ∈ ((dice (d ())).run (served ω.1 (g (e ω))) (G.init, [])).support
    · refine mul_le_mul_right ?_ _
      beta_reduce; split
      · rename_i w; obtain ⟨y, ey, w⟩ := w
        have a := record_le _ _ _ a _ o m; have b := record_le _ _ _ b _ o m
        refine (if_pos (ey ▸ win ω y _ w.2.1 w.1 (le_trans (le_of_eq ?_) a) (fun x hx => by_contra fun no => ?_) w.2.2)).ge
        · generalize o.2.2 = θ
          induction θ with
          | nil => rfl
          | cons e θ ih => cases c : C.msg e.1 <;> simp_all [Calls.signed, add_comm]
        · simpa [no] using (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans b
      · exact zero_le
    · simp [(PMF.apply_eq_zero_iff ..).2 m]

omit hX

/-- A classical forger as a quantum one that leaves its register alone. -/
def classical {PK S} (B : Forger Q R M PK S) : QuantumForger R ⟨Unit, ∅, ⟨fun _ => 1, by simp⟩⟩ PK M S :=
  fun pk => (B pk).subst fun x => .query (.inr x) .pure

theorem meaning_classical {PK S} (B : Forger Q R M PK S) : meaning (classical B) = B := funext fun pk => by
  simp only [meaning, classical, den]
  generalize Reg.init _ = ψ
  induction B pk with
  | pure a => rfl
  | query x k ih => exact congrArg (Comp.query x) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem cost_classical {PK S} {B : Forger Q R M PK S} {pk} (a) {w n} (h : (B pk).Cost w n) : (classical B pk).Cost (weight a w) n :=
  cost_subst (fun _ => cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩) h

/-- Few signed messages are few signing calls of each kind. -/
theorem ncard_le {β} (θ : Hs Y A) (call : β → Y) (inj : call.Injective) (some : ∀ x, (C.msg (call x)).isSome) :
    {x | asked θ (call x)}.ncard ≤ (C.signed θ).length := by
  induction θ with
  | nil => simp
  | cons e θ ih =>
    have fin : {x | asked θ (call x)}.Finite := ((θ.map Prod.fst).finite_toSet.preimage inj.injOn).subset fun x ⟨a, h⟩ => List.mem_map.2 ⟨_, h, rfl⟩
    by_cases c : ∃ x, e.1 = call x
    · obtain ⟨x, c⟩ := c
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (some x)
      have : {y | asked (e :: θ) (call y)} = insert x {y | asked θ (call y)} := by ext y; simp [asked_cons, c, inj.eq_iff, eq_comm]
      rw [this, Calls.signed, List.filterMap_cons_some (c ▸ hm)]
      exact (Set.ncard_insert_le ..).trans (Nat.succ_le_succ ih)
    · have : {y | asked (e :: θ) (call y)} = {y | asked θ (call y)} := by ext y; simp [asked_cons, not_exists.1 c y]
      exact this ▸ ih.trans ((List.sublist_cons_self ..).filterMap _).length_le

end Games.N000012
