import PermutablePRP.Puncturing.Hybrids

/-!
# The reduction is a small circuit

An algorithm that runs in polynomial time with an oracle has oracle circuits of polynomial size. The reduction's tree is such
an oracle, and each of its seeds costs one query to the reduction's own oracle.
-/

noncomputable section
namespace PermutablePRP.Hybrids
open Complexity Cryptography

/-- A list of bits in a register of `t` bits. -/
private def store (t : ℕ) (l : List F2) : Str t := fun i => l.getD i 0

private theorem take_store {t : ℕ} {l : List F2} (h : l.length ≤ t) : (List.ofFn (store t l)).take l.length = l :=
  List.ext_getElem (by simpa using h) fun i _ hi => by simp [store, hi]

private theorem take_answers {X Q Y : Type} (M : OracleAlgorithm X Q F2 Y) (O : Q → F2) (x : X) {i k t : ℕ} (hi : i ≤ k)
    (hk : k ≤ t) : (List.ofFn (store t (M.answers O x k))).take i = M.answers O x i := by
  have earlier : M.answers O x i <+: M.answers O x k := by
    clear hk
    induction hi with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (List.prefix_append ..)
  have all := take_store (t := t) (l := M.answers O x k) (by simpa using hk)
  simpa using (List.prefix_iff_eq_take.1 (earlier.trans (List.prefix_iff_eq_take.2 all.symm))).symm

variable {α : Type} {e : α → Tree} {lam n q m : α → ℕ}

section
variable {Q₀ : Type} [Coded Q₀] {Q R : α → Type} [∀ a, Bits (Q a)] [∀ a, Coded (Q a)] [∀ a, Coded (Idx (Q a))]
  [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))]

/-- A machine with an oracle becomes a circuit, which keeps the answers so far in a register. The question `v` of the machine
is answered by asking `ask a v` and applying `reply a v`. -/
private theorem hasOracleCirc_run {M : OracleAlgorithm Tree Q₀ F2 (List F2)} (hM : M.IsPolyTime)
    (input : ∀ a, Str (q a) → Tree) (ask : ∀ a, Q₀ → Q a) (reply : ∀ a, Q₀ → R a → F2)
    (hq : PTime e q) (hm : PTime e m) (hQ : PSpace e Q) (hR : PSpace e R)
    (hinput : PTime (ext e fun a => Str (q a)) fun p => input p.1 p.2)
    (hask : PTime (ext e fun _ => Q₀) fun p => ask p.1 p.2)
    (hreply : PTime (ext e fun a => Q₀ × R a) fun p => reply p.1 p.2.1 p.2.2) :
    ∃ s, PBound e s ∧ ∀ a, HasOracleCirc (fun (O : Q a → R a) (x : Str (q a)) =>
      store (m a) (M.run (fun v => reply a v (O (ask a v))) (input a x))) (s a) := by
  have rounds : PTime (ext e fun a => Str (q a)) fun p => M.rounds (input p.1 p.2) := hM.rounds.ptime.pull _ hinput
  have query ⦃γ : Type⦄ ⦃c : γ → Tree⦄ ⦃x : γ → Tree⦄ ⦃l : γ → List F2⦄ (hx : PTime c x) (hl : PTime c l) :
    PTime c fun g => M.query (x g) (l g) := hM.query.ptime.pull (fun g => (x g, l g)) (hx.pair hl)
  have output ⦃γ : Type⦄ ⦃c : γ → Tree⦄ ⦃x : γ → Tree⦄ ⦃l : γ → List F2⦄ (hx : PTime c x) (hl : PTime c l) :
    PTime c fun g => M.output (x g) (l g) := hM.output.ptime.pull (fun g => (x g, l g)) (hx.pair hl)
  obtain ⟨t₀, bound, enough⟩ := rounds.pbound.exists_forall_le (by ptime)
  obtain ⟨t, ht, more⟩ := bound.exists_ptime
  -- Three circuits: for the next question, for recording its answer, and for the output.
  obtain ⟨c₁, small₁, asks⟩ := PTime.hasCirc (e := ext e fun a => Fin (t a))
    (f := fun p (s : Str (q p.1) × Str (t p.1)) => ask p.1 (M.query (input p.1 s.1) ((List.ofFn s.2).take p.2)))
    (by ptime [query]) (by ptime) (hQ.pull _ ptree_ext)
  obtain ⟨c₂, small₂, records⟩ := PTime.hasCirc (e := ext e fun a => Fin (t a))
    (f := fun p (s : (Str (q p.1) × Str (t p.1)) × R p.1) => store (t p.1) ((List.ofFn s.1.2).take p.2 ++
      [reply p.1 (M.query (input p.1 s.1.1) ((List.ofFn s.1.2).take p.2)) s.2]))
    (by unfold store; ptime [query]) (.prod (by ptime) (hR.pull _ ptree_ext)) (by ptime)
  obtain ⟨c₃, small₃, outputs⟩ := PTime.hasCirc (e := e) (f := fun a (s : Str (q a) × Str (t a)) =>
    store (m a) (M.output (input a s.1) ((List.ofFn s.2).take (M.rounds (input a s.1)))))
    (by unfold store; ptime [output]) (by ptime) (by ptime)
  obtain ⟨c, small, le⟩ := ((small₁.add small₂).add (PTime.len (hR.pull _ ptree_ext).idx).pbound).exists_forall_le
    (Listed.fin ht).bounded
  refine ⟨fun a => t a * c a + c₃ a, (ht.pbound.mul small).add small₃, fun a => ?_⟩
  have register (i : ℕ) (hi : i ≤ t a) : HasOracleCirc (fun (O : Q a → R a) x =>
      store (t a) (M.answers (fun v => reply a v (O (ask a v))) (input a x) i)) (i * c a) := by
    induction i with
    | zero => exact (IsProj.const (store (t a) [])).hasCirc.hasOracleCirc
    | succ i ih =>
      refine (((ih (by omega)).share ((HasOracleCirc.query.comp (asks ⟨a, i, hi⟩).hasOracleCirc).share
        (records ⟨a, i, hi⟩).hasOracleCirc)).congr fun O x => ?_).mono ?_
      · simp only [take_answers M _ _ le_rfl (Nat.le_of_succ_le hi)]
        rfl
      · have : c₁ ⟨a, i, hi⟩ + c₂ ⟨a, i, hi⟩ + len (R a) ≤ c a := le ⟨a, i, hi⟩
        rw [Nat.succ_mul]
        omega
  exact ((register _ le_rfl).share (outputs a).hasOracleCirc).congr fun O x => by
    simp only [take_answers M _ _ ((enough ⟨a, x⟩).trans (more a)) le_rfl]
    rfl

end

/-- Whatever is computed in polynomial time from the seeds of a tree is computed, on the reduction's tree, by a circuit of
polynomial size with the reduction's oracle. -/
theorem hasOracleCirc_splice {G : ∀ lam, Str lam → Str lam × Str lam} (hG : Efficient G)
    (f : ∀ a, Seeds (lam a) → Str (q a) → Str (m a)) (hlam : PTime e lam) (hn : PTime e n) (hq : PTime e q) (hm : PTime e m)
    (hf : OTime (ext (fun p : Σ a, Seeds (lam a) => e p.1) fun p => Str (q p.1)) (fun v => f v.1.1 v.1.2 v.2)
      fun v => seedOracle v.1.2) :
    ∃ s, PBound e s ∧ ∀ a, ∀ j < n a, HasOracleCirc (fun O => f a (splice (G (lam a)) (n a) j O)) (s a) := by
  have length : PTime (fun p : Σ a, Seeds (lam a) => e p.1) fun p => m p.1 := hm.pull Sigma.fst .self
  obtain ⟨M, hM, computes⟩ := OTime.exists_algorithm (x := ext (fun p : Σ a, Seeds (lam a) => e p.1) fun p => Str (q p.1))
    (hf.apply fun _ y => List.ofFn y)
  obtain ⟨s, small, circuit⟩ := hasOracleCirc_run (e := ext e fun a => Fin (n a)) (q := fun p => q p.1) (m := fun p => m p.1)
    hM (fun p x => .node (e p.1) (enc x)) (fun p v => pad (n p.1) (v.1.take p.2))
    (fun p v (r : Str (lam p.1) × Str (lam p.1) × Str (lam p.1)) => seedOracle (splice (G (lam p.1)) (n p.1) p.2 fun _ => r) v)
    hq.weaken hm.weaken (by ptime) (by ptime) (PTree.node (PTree.fst (PTree.fst .self)) (PTree.snd .self)) (by unfold pad; ptime)
    (by simp only [seedOracle, splice, halfAt]; ptime [ptime_ggm hG])
  obtain ⟨s', small', le⟩ := small.exists_forall_le (Listed.fin hn).bounded
  refine ⟨s', small', fun a j hj => ((circuit ⟨a, j, hj⟩).congr fun O x => ?_).mono (le _)⟩
  refine .trans ?_ (congrArg (store (m a)) (computes ⟨⟨a, splice (G (lam a)) (n a) j O⟩, x⟩)).symm
  exact funext fun i => by simp [store]

end PermutablePRP.Hybrids
