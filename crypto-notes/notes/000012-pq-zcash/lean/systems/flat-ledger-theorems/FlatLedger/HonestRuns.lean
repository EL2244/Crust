import FlatLedger.CompilerBridge
/-! The honest prover as a tree of oracle queries: it grinds round by round, and its compiled proofs pass Check. -/
open Classical TapeTheorems
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace FlatLedger.Honest

section trees
variable {Q A σ : Type} [Fintype A]
/-- All queries sampled on a run, those that fail the grinding test included. -/
def asked : (t : Tree Q A) → t.Run → List Q
  | .leaf, _ => []
  | .coin _ _ nx, ⟨i, H⟩ => asked (nx i) H
  | .sample q fl _, .inl H => q :: asked fl H
  | .sample q _ fk, .inr ⟨a, H⟩ => q :: asked (fk a) H
theorem qlog_fail {q} {f : Tree Q A} {k} (H) : (Tree.sample q f k).qlog (.inl H) = f.qlog H := List.map_map
theorem qlog_fork {q f} {k : A → Tree Q A} (a H) : (Tree.sample q f k).qlog (.inr ⟨a, H⟩) = (q, a) :: (k a).qlog H :=
  congrArg (List.cons _) List.map_map
theorem asked_spec (t : Tree Q A) : ∀ H, t.nq H = (asked t H).length ∧ ((t.qlog H).map Prod.fst).Sublist (asked t H) := by
  induction t with
  | leaf => exact fun _ => ⟨rfl, .slnil⟩
  | coin n μ nx ih =>
    rintro ⟨i, H⟩
    have e : (Tree.coin n μ nx).qlog ⟨i, H⟩ = (nx i).qlog H := List.map_map
    rw [e]; exact ih i H
  | sample q fl fk ih1 ih2 =>
    rintro (H | ⟨a, H⟩)
    · rw [qlog_fail]; exact ⟨congrArg (· + 1) (ih1 H).1, (ih1 H).2.cons _⟩
    · rw [qlog_fork]; exact ⟨congrArg (· + 1) (ih2 a H).1, (ih2 a H).2.cons₂ _⟩

/-- Try the nonces ν, ν + 1, ... until a query passes its grinding test, at most n of them. -/
def grind (q : ℕ → Q) (k : ℕ → A → Tree Q A) : ℕ → ℕ → Tree Q A
  | 0, _ => .leaf
  | n+1, ν => .sample (q ν) (grind q k n (ν + 1)) (k ν)
def gout (q : ℕ → Q) (k : ℕ → A → Tree Q A) (o : ∀ ν a, (k ν a).Run → Option σ) : ∀ n ν, (grind q k n ν).Run → Option σ
  | 0, _ => fun _ => none
  | n+1, ν => Sum.elim (gout q k o n (ν + 1)) fun H : Σ a, (k ν a).Run => o ν H.1 H.2
theorem grind_spec (q : ℕ → Q) (k : ℕ → A → Tree Q A) (o : ∀ ν a, (k ν a).Run → Option σ) (n) : ∀ ν H,
    (gout q k o n ν H = none ∧ asked _ H = (List.range' ν n).map q) ∨
    ∃ m < n, ∃ μ, μ = ν + m ∧ ∃ a H', gout q k o n ν H = o μ a H' ∧
      asked _ H = (List.range' ν (m + 1)).map q ++ asked (k μ a) H' ∧ (grind q k n ν).qlog H = (q μ, a) :: (k μ a).qlog H' := by
  induction n with
  | zero => exact fun _ _ => .inl ⟨rfl, rfl⟩
  | succ n ih =>
    rintro ν (H | ⟨a, H⟩)
    · rcases ih (ν + 1) H with ⟨x, y⟩ | ⟨m, hm, μ, e, a, H', x, y, z⟩
      · exact .inl ⟨x, congrArg (List.cons _) y⟩
      · exact .inr ⟨m + 1, by omega, μ, by omega, a, H', x, congrArg (List.cons _) y, (qlog_fail H).trans z⟩
    · exact .inr ⟨0, by omega, ν, rfl, a, H, rfl, rfl, qlog_fork a H⟩
theorem grind_prob (O : Oracle Q A) (q : ℕ → Q) (k : ℕ → A → Tree Q A) (o : ∀ ν a, (k ν a).Run → Option σ) {g δ : ℝ}
    (g1 : g ≤ 1) (d0 : 0 ≤ δ) (hg : ∀ ν, g ≤ O.γ (q ν)) (hk : ∀ ν a, (Tree.law O (k ν a)).P (o ν a · = none) ≤ δ) (n) :
    ∀ ν, (Tree.law O (grind q k n ν)).P (gout q k o n ν · = none) ≤ (1 - g) ^ n + δ := by
  induction n with
  | zero => exact fun _ => (Law.P_le_one _ _).trans (by simpa using d0)
  | succ n ih =>
    intro ν
    refine (Tree.E_sample O (q := q ν) (fl := grind q k n (ν + 1)) (fk := k ν) _).trans_le ?_
    have a := mul_le_mul_of_nonneg_left (ih (ν + 1)) (sub_nonneg.mpr (O.γ1 (q ν)))
    have b := mul_le_mul_of_nonneg_left (Law.E_le (O.law (q ν)) (hk ν)) (O.γ0 (q ν))
    have c := mul_le_mul_of_nonneg_right (sub_le_sub_left (hg ν) 1) (pow_nonneg (sub_nonneg.mpr g1) n)
    refine (add_le_add a b).trans ?_
    rw [pow_succ']; nlinarith

variable (q : ℕ → (ℕ → ℕ × A) → ℕ → Q) (N : ℕ)
/-- Rounds n, n + 1, ..., each with N tries; the state records each round's nonce and answer. -/
def rounds : ℕ → ℕ → (ℕ → ℕ × A) → Tree Q A
  | 0, _, _ => .leaf
  | r+1, n, s => grind (q n s) (fun ν a => rounds r (n + 1) (Function.update s n (ν, a))) N 0
/-- The final state, if no round ran out of nonces. -/
def fin : ∀ r n s, (rounds q N r n s).Run → Option (ℕ → ℕ × A)
  | 0, _, s => fun _ => some s
  | r+1, n, s => gout _ _ (fun ν a => fin r (n + 1) (Function.update s n (ν, a))) N 0
theorem rounds_spec (ix : Q → ℕ) (R : ℕ) (hix : ∀ n < R, ∀ s ν, ix (q n s ν) = n)
    (inj : ∀ n < R, ∀ s, ∀ ν < N, ∀ ν' < N, q n s ν = q n s ν' → ν = ν')
    (loc : ∀ n s s', (∀ j < n, s j = s' j) → q n s = q n s') (r) : ∀ n s, n + r ≤ R → ∀ H : (rounds q N r n s).Run,
    (asked _ H).length ≤ r * N ∧ (asked _ H).Nodup ∧ (∀ x ∈ asked _ H, n ≤ ix x) ∧ ∀ s', fin q N r n s H = some s' →
      (∀ j < n, s j = s' j) ∧ ∀ j, n ≤ j → j < n + r → (s' j).1 < N ∧ (q j s' (s' j).1, (s' j).2) ∈ (rounds q N r n s).qlog H := by
  induction r with
  | zero =>
    exact fun n s _ H => ⟨le_rfl.trans (Nat.zero_le _), List.nodup_nil, fun _ h => (nomatch h), fun s' e =>
      ⟨fun _ _ => by cases e; rfl, fun j a b => by omega⟩⟩
  | succ r ih =>
    intro n s hn H
    have nd : ∀ m ≤ N, ((List.range' 0 m).map (q n s)).Nodup ∧ ∀ x ∈ (List.range' 0 m).map (q n s), ix x = n := fun m hm =>
      ⟨List.Nodup.map_on (fun a ha b hb => inj n (by omega) s a (by have := List.mem_range'_1.mp ha; omega) b
        (by have := List.mem_range'_1.mp hb; omega)) List.nodup_range', fun x hx => by
        obtain ⟨ν, -, rfl⟩ := List.mem_map.mp hx; exact hix n (by omega) s ν⟩
    rcases grind_spec (q n s) _ (fun ν a => fin q N r (n + 1) (Function.update s n (ν, a))) N 0 H with
      ⟨x, y⟩ | ⟨m, hm, μ, e, a, H', x, y, z⟩
    · refine ⟨y ▸ by rw [List.length_map, List.length_range']; nlinarith, y ▸ (nd N le_rfl).1,
        fun u hu => ((nd N le_rfl).2 u (y ▸ hu)).ge, fun s' e => ?_⟩
      cases x.symm.trans e
    · obtain rfl : μ = m := by omega
      obtain ⟨a1, a2, a3, a4⟩ := ih (n + 1) _ (by omega) H'
      obtain ⟨b1, b2⟩ := nd (μ + 1) hm
      refine ⟨y ▸ by rw [List.length_append, List.length_map, List.length_range']; nlinarith,
        y ▸ List.nodup_append.mpr ⟨b1, a2, fun u hu v hv e => by have := b2 u hu; have := a3 v hv; subst e; omega⟩,
        fun u hu => (List.mem_append.mp (y ▸ hu)).elim (fun h => (b2 u h).ge) fun h => by have := a3 u h; omega, fun s' e => ?_⟩
      obtain ⟨c1, c2⟩ := a4 s' (x.symm.trans e)
      have lo : ∀ j < n, s j = s' j := fun j hj => (Function.update_of_ne hj.ne _ _).symm.trans (c1 j (by omega))
      refine ⟨lo, fun j h1 h2 => ?_⟩
      rcases h1.eq_or_lt with rfl | h1
      · have : s' n = (μ, a) := (c1 n (by omega)).symm.trans (Function.update_self _ _ _)
        rw [this, ← loc n s s' lo]
        exact ⟨hm, z ▸ List.mem_cons_self⟩
      · exact ⟨(c2 j h1 (by omega)).1, z ▸ List.mem_cons_of_mem _ (c2 j h1 (by omega)).2⟩
theorem rounds_prob (O : Oracle Q A) {g : ℝ} (g1 : g ≤ 1) (hg : ∀ n s ν, g ≤ O.γ (q n s ν)) (r) :
    ∀ n s, (Tree.law O (rounds q N r n s)).P (fin q N r n s · = none) ≤ r * (1 - g) ^ N := by
  induction r with
  | zero => exact fun n s => (Law.P_mono _ fun _ h => nomatch h).trans (by rw [Law.P_false]; simp)
  | succ r ih =>
    intro n s
    refine (grind_prob O (q n s) _ _ g1 (mul_nonneg r.cast_nonneg (pow_nonneg (sub_nonneg.mpr g1) N)) (hg n s)
      (fun ν a => ih _ _) N 0).trans_eq ?_
    push_cast; ring
end trees

variable {W : Type} (C : Comp W)
/-- The Merkle tree over the salted columns, and the siblings along a path. -/
def tn (tab : ℕ → C.Salt × C.Sym) : ℕ → ℕ → W
  | 0, p => C.h (C.col (tab p))
  | i+1, p => C.h (C.nd (i + 1) (tn tab i (2 * p), tn tab i (2 * p + 1)))
def sibs (tab : ℕ → C.Salt × C.Sym) : ℕ → ℕ → ℕ → List W
  | 0, _, _ => []
  | k+1, i, p => tn C tab i (if p % 2 = 0 then p + 1 else p - 1) :: sibs tab k (i + 1) (p / 2)
theorem climb_sibs (tab k) : ∀ i p, (sibs C tab k i p).length = k ∧
    C.rclimb i (tn C tab i p) p (sibs C tab k i p) = tn C tab (i + k) (p / 2 ^ k) := by
  induction k with
  | zero => intro i p; simp [sibs, Comp.rclimb]
  | succ k ih =>
    intro i p
    have : C.h (C.nd (i + 1) (kids p (tn C tab i p) (tn C tab i (if p % 2 = 0 then p + 1 else p - 1)))) =
        tn C tab (i + 1) (p / 2) := by
      unfold kids; split_ifs with c
      · rw [tn, show 2 * (p / 2) = p by omega]
      · rw [tn, show 2 * (p / 2) = p - 1 by omega, show p - 1 + 1 = p by omega]
    simp only [sibs, Comp.rclimb, this, ih, List.length_cons, true_and]
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show i + 1 + k = i + (k + 1) by omega]

/-- What a prover fixes before its first query: type, statement, ports, salted columns, the message that answers each
list of challenges (newest first), and its nonces. -/
structure Prover where
  ty : C.Ty
  x : C.Stmt
  y : C.Port
  tab : ℕ → C.Salt × C.Sym
  msg : List C.Chal → C.Msg
  non : ℕ → C.Nonce
variable {C}
def hist (a : ℕ → C.sys.Ans) : ℕ → List C.Chal
  | 0 => []
  | i+1 => (a i).2 :: hist a i
namespace Prover
variable (p : Prover C) (ν : ℕ → ℕ) (a : ℕ → C.sys.Ans)
def rt : HX W := C.form (tn C p.tab C.lo) C.hi 0
theorem rt_eq : p.rt = C.form (tn C p.tab C.lo) C.hi 0 := rfl
def tau : ℕ → Tau C.Port (HX W) C.Nonce C.Msg
  | 0 => .first p.y p.rt (p.non (ν 0))
  | i+1 => .next (tau i) (p.msg (hist a (i + 1))) (p.non (ν (i + 1)))
/-- The compiled proof with nonces ν and answers a. -/
noncomputable def proof : C.sys.Proof :=
  ⟨p.ty, p.x, fun i => C.sys.D p.ty i (p.tau ν a i), fun i => (a i).2, fun i => (a i).1, p.y, p.rt, fun i => p.non (ν i),
    fun i => p.msg (hist a i), fun j => ⟨(p.tab j).2, (p.tab j).1,
      Comp.lift 0 (sibs C p.tab C.lo 0 j) ++ C.upper (tn C p.tab C.lo) 0 C.hi (j / 2 ^ C.lo)⟩, none⟩
theorem tau_eq : ∀ i, (p.proof ν a).τ i = p.tau ν a i
  | 0 => rfl
  | i+1 => by rw [Sys.Proof.τ, tau, tau_eq i]; rfl
/-- Completeness of the compiler: if the IOP's verifier accepts, Check passes. -/
theorem check (hl : (C.iop p.ty).ℓ ≤ 2 ^ (C.lo + C.hi))
    (v : (C.iop p.ty).V (p.x, p.y) ((p.proof ν a).c (C.iop p.ty).last) (a (C.iop p.ty).last).2 fun j => (p.tab j).2) :
    (p.proof ν a).Check := by
  refine ⟨fun i _ => by rw [tau_eq]; rfl, fun j hj => ?_, v⟩
  have := climb_sibs C p.tab C.lo 0 j
  rw [zero_add] at this
  exact C.path_ok _ (p.tab j) j ((Finset.mem_range.mp ((C.iop p.ty).pos_sub _ hj)).trans_le hl) _ this.1 this.2
variable {ν a} {ν' : ℕ → ℕ} {a' : ℕ → C.sys.Ans}
theorem hist_congr : ∀ i, (∀ j < i, (a j).2 = (a' j).2) → hist a i = hist a' i
  | 0, _ => rfl
  | i+1, h => by rw [hist, hist, h i (by omega), hist_congr i fun j hj => h j (by omega)]
theorem tau_congr : ∀ i, (∀ j ≤ i, ν j = ν' j) → (∀ j < i, (a j).2 = (a' j).2) → p.tau ν a i = p.tau ν' a' i
  | 0, h, _ => by rw [tau, tau, h 0 le_rfl]
  | i+1, h, g => by
    rw [tau, tau, h _ le_rfl, hist_congr _ g, tau_congr i (fun j hj => h j (by omega)) fun j hj => g j (by omega)]
theorem ds_congr : ∀ i, (∀ j ≤ i, ν j = ν' j) → (∀ j < i, (a j).2 = (a' j).2) → (p.proof ν a).ds i = (p.proof ν' a').ds i
  | 0, h, g => congrArg (fun τ => [C.sys.D p.ty 0 τ]) (p.tau_congr 0 h g)
  | i+1, h, g => congrArg₂ List.cons (congrArg (C.sys.D p.ty (i + 1)) (p.tau_congr _ h g))
      (ds_congr i (fun j hj => h j (by omega)) fun j hj => g j (by omega))
theorem q_congr (i) (h : ∀ j ≤ i, ν j = ν' j) (g : ∀ j < i, a j = a' j) : (p.proof ν a).q i = (p.proof ν' a').q i := by
  have := p.ds_congr i h fun j hj => congrArg Prod.snd (g j hj)
  cases i with
  | zero => simp only [Sys.Proof.q, this]; rfl
  | succ i => simp only [Sys.Proof.q, this]; exact congrArg (fun z : C.sys.Ans => Sys.Query.mk _ _ _ _ (some z.1)) (g i (by omega))
/-- Distinct nonces below N give distinct digests. -/
def Apart (N : ℕ) : Prop := ∀ i ν ν' a, (∀ j < i, ν j = ν' j) → ν i < N → ν' i < N →
  C.sys.D p.ty i (p.tau ν a i) = C.sys.D p.ty i (p.tau ν' a i) → ν i = ν' i
/-- Then the digests and the earlier challenges fix all that the digests hash. -/
theorem tau_of_ds {N} (ap : p.Apart N) (i) (n : ∀ j ≤ i, ν j < N) (n' : ∀ j ≤ i, ν' j < N) (g : ∀ j < i, (a j).2 = (a' j).2)
    (d : (p.proof ν a).ds i = (p.proof ν' a').ds i) : p.tau ν a i = p.tau ν' a' i := by
  have : ∀ k ≤ i + 1, ∀ j < k, ν j = ν' j := fun k => by
    induction k with
    | zero => exact fun _ _ h => by omega
    | succ k ih =>
      intro hk j hj
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | c
      · refine ap j ν ν' a (ih (by omega)) (n j (by omega)) (n' j (by omega)) ?_
        exact (Sys.Proof.d_eq (Sys.Proof.ds_down d j (by omega))).trans
          (congrArg (C.sys.D p.ty j) (p.tau_congr (ν := ν') j (fun _ _ => rfl) fun k hk => (g k (by omega)).symm))
      · exact ih (by omega) j c
  exact p.tau_congr i (fun j hj => this (i + 1) le_rfl j (by omega)) g
end Prover
end FlatLedger.Honest
