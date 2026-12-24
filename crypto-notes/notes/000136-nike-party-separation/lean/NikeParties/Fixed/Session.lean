import NikeParties.Basic.Reads
import NikeParties.Basic.RandomTable
import Shared.Probability.Birthday

/-!
# Protocol 5.4 is secure on average, even if part of the oracle is prescribed

The public keys and the common key look uniform unless the attacker finds a private key for one of the public keys, and
a small partial oracle does not make that search much easier. This is inequality (7.1), with a further term `k / 2 ^ n`
that does no harm.
-/

noncomputable section

namespace NikeParties

open Cryptography (QueryAlg Possible given)

variable {k n L : ℕ}

/-- The public keys of `k` parties, and a key. -/
abbrev Session (k : ℕ) : Type := (Fin k → Word) × Word

/-- The public keys and the common key of Protocol 5.4, when the private keys are `x`. -/
def Table.session (T : Table) (x : Fin k → Word) : Session k :=
  (fun i => T (.g (x i)), T (.f (Finset.univ.image fun i => T (.g (x i)))))

/-- An execution of Protocol 5.4 with private keys of `n` bits. -/
def realSession (k n : ℕ) (T : Table) : Law (Session k) := ((randomWord n).iid (Fin k)).map T.session

/-- Uniform strings of the same lengths. -/
def uniformSession (k n : ℕ) : Law (Session k) := ((randomWord (3 * n)).iid (Fin k)).prod (randomWord n)

namespace Fixed

/-! ## Uniform strings avoid small sets -/

theorem mass_randomWord_le (n : ℕ) (w : Word) : (randomWord n).mass w ≤ 1 / 2 ^ n := by
  rw [mass_randomWord]
  split_ifs
  exacts [le_rfl, by positivity]

theorem pr_hits_le {α : Type} {h : Word → α} (inj : Function.Injective h) {A : Finset α} {a : ℕ} (small : A.card ≤ a) :
    (((randomWord n).iid (Fin k)).pr fun x => ∃ i, h (x i) ∈ A) ≤ k * a / 2 ^ n := by
  have one (b : α) : ((randomWord n).pr fun w => h w = b) ≤ 1 / 2 ^ n := by
    by_cases hit : ∃ w, h w = b
    · obtain ⟨w, rfl⟩ := hit
      exact (Law.pr_mono _ fun _ e => inj e).trans (mass_randomWord_le n w)
    · rw [Law.pr_eq_zero _ (not_exists.1 hit)]
      positivity
  calc _ ≤ Fintype.card (Fin k) * (A.card * (1 / 2 ^ n : ℝ)) :=
        Law.pr_exists_le_card_mul_const _ fun i => (Law.pr_pi_apply _ i (h · ∈ A)).trans_le <|
          (Law.pr_mono _ fun w hw => ⟨h w, hw, rfl⟩).trans (Law.pr_exists_mem_le_card_mul _ A fun b _ => one b)
    _ ≤ k * (a * (1 / 2 ^ n : ℝ)) := by rw [Fintype.card_fin]; gcongr
    _ = _ := by ring

theorem pr_not_injective_le (k n : ℕ) :
    (((randomWord n).iid (Fin k)).pr fun x => ¬Function.Injective x) ≤ k * k / 2 ^ n := by
  refine (Law.pr_iid_not_injective_le _).trans ?_
  rw [Fintype.card_fin, div_eq_mul_one_div]
  exact mul_le_mul (by exact_mod_cast (Nat.choose_le_pow k 2).trans_eq (sq k))
    (Law.ex_le_const _ (mass_randomWord_le n)) (Law.ex_nonneg _ _ (Law.mass_nonneg _)) (by positivity)

/-- A set of uniform public keys is unlikely to be in a given partial oracle. -/
theorem pr_set_mem_le (hk : 1 ≤ k) (P : View) :
    ((uniformSession k n).pr fun s => .f (Finset.univ.image s.1) ∈ P.map Prod.fst) ≤ k * P.length / 2 ^ n := by
  have one (p : Point) : (((randomWord (3 * n)).iid (Fin k)).pr fun y => .f (Finset.univ.image y) = p) ≤ k / 2 ^ n := by
    by_cases hit : ∃ y : Fin k → Word, .f (Finset.univ.image y) = p
    · obtain ⟨y', rfl⟩ := hit
      calc _ ≤ ((randomWord (3 * n)).iid (Fin k)).pr fun y => ∃ i, y i = y' ⟨0, hk⟩ := Law.pr_mono _ fun y h => by
            simpa using (Point.f.inj h).ge (Finset.mem_image_of_mem y' (Finset.mem_univ ⟨0, hk⟩))
        _ ≤ Fintype.card (Fin k) * (1 / 2 ^ (3 * n) : ℝ) := Law.pr_exists_le_card_mul_const _ fun i =>
            (Law.pr_pi_apply (A := fun _ => Word) _ i (· = y' ⟨0, hk⟩)).trans_le (mass_randomWord_le ..)
        _ ≤ _ := by
            rw [Fintype.card_fin, mul_one_div]
            exact div_le_div_of_nonneg_left k.cast_nonneg (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    · rw [Law.pr_eq_zero _ (not_exists.1 hit)]
      positivity
  calc _ = ((randomWord (3 * n)).iid (Fin k)).pr fun y => ∃ e ∈ P.toFinset, .f (Finset.univ.image y) = e.1 := by
        simp only [uniformSession, Law.pr_prod', Law.ex_const, List.mem_map, List.mem_toFinset, eq_comm]
    _ ≤ P.toFinset.card * (k / 2 ^ n : ℝ) := Law.pr_exists_mem_le_card_mul _ _ fun e _ => one e.1
    _ ≤ P.length * (k / 2 ^ n : ℝ) := by gcongr; exact P.toFinset_card_le
    _ = _ := by ring

/-- A uniform public key is unlikely to have any private key. -/
theorem pr_has_privateKey_le (hn : 1 ≤ n) {T : Table} (hT : T ∈ (randomTable k L).support) :
    ((uniformSession k n).pr fun s => ∃ i x, T (.g x) = s.1 i) ≤ k / 2 ^ n := by
  obtain ⟨blank, width⟩ := mem_support_randomTable.1 hT
  simp only [uniformSession, Law.pr_prod', Law.ex_const]
  calc _ ≤ ((randomWord (3 * n)).iid (Fin k)).pr fun y => ∃ i, id (y i) ∈ (words n).image fun x => T (.g x) := by
        refine Law.pr_mono_support _ fun y hy ⟨i, x, h⟩ => ⟨i, Finset.mem_image.2 ⟨x, mem_words.2 ?_, h⟩⟩
        have length : (T (.g x)).length = 3 * n := h ▸ mem_support_randomWord.1 (Law.mem_support_pi.1 hy i)
        by_cases short : Point.g x ∈ points k L
        · rw [width _ short, Point.width] at length
          omega
        · rw [blank _ short, List.length_nil] at length
          omega
    _ ≤ k * (2 ^ n : ℕ) / 2 ^ (3 * n) := pr_hits_le Function.injective_id (Finset.card_image_le.trans (card_words n).le)
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega)) k.cast_nonneg

/-! ## Without access to the oracle, a session is nearly uniform -/

variable {x : Fin k → Word} {P : View}

theorem map_publicKeys (hL : n ≤ L) (length : ∀ i, (x i).length = n) (inj : Function.Injective x) :
    ((randomTable k L).map fun T i => T (.g (x i))) = (randomWord (3 * n)).iid (Fin k) := by
  have mem (i) : Point.g (x i) ∈ points k L := g_mem_points.2 ((length i).trans_le hL)
  simp only [randomTable, Law.map_map, mem, dite_true]
  refine (Law.pi_map_comp (fun p : points k L => randomWord (p.val.width k)) (e := fun i => ⟨_, mem i⟩)
    fun i j h => inj (Point.g.inj (Subtype.mk.inj h))).trans ?_
  simp only [Point.width, length]

theorem map_session (hk : 1 ≤ k) (hL : n ≤ L) (length : ∀ i, (x i).length = n) (inj : Function.Injective x) :
    (randomTable k L).map (·.session x) = uniformSession k n := by
  have secret (y) (hy : y ∈ ((randomWord (3 * n)).iid (Fin k)).support) :
      (randomTable k L).map (· (.f (Finset.univ.image y))) = randomWord n := by
    have long : ∀ w ∈ Finset.univ.image y, w.length = 3 * n := by simpa using Law.mem_support_pi.1 hy
    have mem : .f (Finset.univ.image y) ∈ points k L :=
      f_mem_points.2 ⟨n, hL, long, Finset.card_image_le.trans (by simp)⟩
    have first := Finset.mem_image_of_mem y (Finset.mem_univ ⟨0, hk⟩)
    rw [randomTable_map_apply mem, width_f mem first, long _ first, Nat.mul_div_cancel_left _ three_pos]
  refine Law.ext' fun ψ => ?_
  calc _ = ((randomTable k L).map fun T i => T (.g (x i))).ex fun y =>
          ((randomTable k L).map (· (.f (Finset.univ.image y)))).ex fun z => ψ (y, z) := by
        rw [Law.ex_map, (isProduct_randomTable k L).resample (S := fun _ => Set.range .g) fun _ _ _ => rfl]
        simp [Table.session]
    _ = _ := by
        rw [map_publicKeys hL length inj]
        exact Law.ex_congr_support _ fun y hy => by rw [secret y hy]; rfl

/-- A partial oracle that contains none of the private keys matters only if it contains their secret. -/
theorem close_session_of_unknown (hk : 1 ≤ k) (hL : n ≤ L) (hP : Possible (randomTable k L) P)
    (length : ∀ i, (x i).length = n) (inj : Function.Injective x) (unknown : ∀ i, .g (x i) ∉ P.map Prod.fst) :
    Close (k * P.length / 2 ^ n) (uniformSession k n) ((given (randomTable k L) P).map (Table.session · x)) := by
  refine close_of_pr_le fun E => ?_
  let Known (s : Session k) := Point.f (Finset.univ.image s.1) ∈ P.map Prod.fst
  have same : ((given (randomTable k L) P).pr fun T => ¬Known (Table.session T x) ∧ E (Table.session T x)) =
      (uniformSession k n).pr fun s => ¬Known s ∧ E s := by
    rw [← map_session hk hL length inj]
    refine (isProduct_randomTable k L).pr_given hP fun T T' h => ?_
    simp only [Known, Table.session, h _ (unknown _)]
    exact and_congr_right fun new => by rw [h _ new]
  exact (Law.pr_le_add _ (F := fun s => ¬Known s ∧ E s) (G := Known) fun s => by tauto).trans
    (add_le_add (same.ge.trans (Law.pr_mono _ fun _ => And.right)) (pr_set_mem_le hk P))

/-- The session is nearly uniform, and nearly independent of the private keys. -/
theorem close_session (hk : 1 ≤ k) (hL : n ≤ L) (hP : Possible (randomTable k L) P) :
    Close (k * (k + 2 * P.length) / 2 ^ n) (((randomWord n).iid (Fin k)).prod (uniformSession k n))
      (((randomWord n).iid (Fin k)).bind fun x => (given (randomTable k L) P).map fun T => (x, Table.session T x)) := by
  let keys := (randomWord n).iid (Fin k)
  let Bad (x : Fin k → Word) := ¬Function.Injective x ∨ ∃ i, Point.g (x i) ∈ (P.map Prod.fst).toFinset
  have rare : (keys.pr fun x => x ∈ keys.support → Bad x) ≤ k * k / 2 ^ n + k * P.length / 2 ^ n :=
    (keys.pr_mono_support fun x hx h => h hx).trans <| (keys.pr_or_le ..).trans <| add_le_add (pr_not_injective_le k n)
      (pr_hits_le (fun _ _ => Point.g.inj) ((List.toFinset_card_le _).trans (List.length_map _).le))
  refine (Close.bind_of_bad keys (ε := k * P.length / 2 ^ n) (bad := fun x => x ∈ keys.support → Bad x) (by positivity)
    fun x good => ?_).mono ((add_le_add le_rfl rare).trans_eq (by ring))
  simp only [Bad, Classical.not_imp, not_or, not_not, not_exists, List.mem_toFinset] at good
  exact (close_session_of_unknown hk hL hP (fun i => mem_support_randomWord.1 (Law.mem_support_pi.1 good.1 i))
    good.2.1 good.2.2).map (x, ·)

/-! ## The oracle helps only an attacker who finds a private key -/

/-- The attacker `D` looks up points of the table directly. It may look up any of them, except that it asks for the
secret of the session only if one of the public keys has a private key. -/
def SparesSession (D : Session k → QueryAlg Point Word Bool) : Prop :=
  ∀ s (T : Table), .f (Finset.univ.image s.1) ∈ (D s).asked T → ∃ i x, T (.g x) = s.1 i

/-- An attacker that queries the oracle is of this kind. -/
theorem sparesSession_byPoints (D : Session k → Alg Bool) : SparesSession fun s => byPoints (D s) := fun _ _ read =>
  let ⟨x, _, opens⟩ := exists_key_of_mem_reads (List.mem_toFinset.2 read)
  let ⟨i, _, e⟩ := Finset.mem_image.1 opens
  ⟨i, x, e.symm⟩

/-- The algorithm `A` reads one of the private keys `x`, or one of the public keys `y` has a private key. -/
def Finds (A : QueryAlg Point Word Bool) (T : Table) (x y : Fin k → Word) : Prop :=
  (∃ i, .g (x i) ∈ (A.asked T).toFinset) ∨ ∃ i x', T (.g x') = y i

variable {D : Session k → QueryAlg Point Word Bool}

/-- Until it finds a private key, the attacker might as well be given an independent oracle. -/
theorem pr_le_pr_independent {μ : Law Table} (hμ : IsProduct μ) (spares : SparesSession D) (x : Fin k → Word)
    (b : Bool) : (μ.pr fun T => (D (T.session x)).run T = b) ≤ μ.ex fun T => μ.pr fun T' =>
      (D (T.session x)).run T' = b ∨ Finds (D (T.session x)) T' x (T.session x).1 := by
  let used (T : Table) : Set Point := insert (.f (Finset.univ.image (T.session x).1)) (Set.range fun i => .g (x i))
  have determined : Determines used fun T : Table => T.session x := fun T T' same => by
    simp only [Table.session, fun i => same (.g (x i)) (.inr ⟨i, rfl⟩)]
    exact congrArg _ (same _ (.inl rfl))
  have stopping : IsStoppingSet used := fun T T' same => by simp only [used, determined same]
  rw [hμ.pr_resample stopping determined fun s T => (D s).run T = b]
  refine μ.ex_mono fun T => μ.pr_mono fun T' h => or_iff_not_imp_right.2 fun none => ?_
  rw [← h]
  refine (QueryAlg.run_congr fun p read => splice_of_notMem ?_).symm
  rintro (rfl | ⟨i, rfl⟩)
  · exact none (.inr (spares _ _ read))
  · exact none (.inl ⟨i, List.mem_toFinset.2 read⟩)

theorem pr_finds_le {S : ℕ} (hn : 1 ≤ n) (few : ∀ s, (D s).AtMost (S * 2)) {T : Table}
    (hT : T ∈ (randomTable k L).support) :
    ((((randomWord n).iid (Fin k)).prod (uniformSession k n)).pr fun w => Finds (D w.2) T w.1 w.2.1) ≤
      k * (2 * S + 1) / 2 ^ n :=
  calc _ ≤ (k * (S * 2 : ℕ) / 2 ^ n + k / 2 ^ n : ℝ) := by
        refine (Law.pr_or_le ..).trans (add_le_add ?_ ?_)
        · rw [Law.pr_prod']
          exact Law.ex_le_const _ fun s => pr_hits_le (fun _ _ => Point.g.inj) ((few s).card_le T)
        · rw [Law.pr_prod]
          exact Law.ex_le_const _ fun _ => pr_has_privateKey_le hn hT
    _ = _ := by push_cast; ring

/-- **Inequality (7.1) for the attacker of Remark 7.5,** who may also look up the secrets of other sets. It reads
`2S` points. -/
theorem pr_real_le_pr_uniform_of_spares {S : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hL : n ≤ L)
    (hP : Possible (randomTable k L) P) (spares : SparesSession D) (few : ∀ s, (D s).AtMost (S * 2)) (b : Bool) :
    let Ω : Law Table := given (randomTable k L) P
    (Ω.ex fun T => (realSession k n T).pr fun s => (D s).run T = b) ≤
      (Ω.ex fun T => (uniformSession k n).pr fun s => (D s).run T = b) +
        k * (k + 2 * (P.length + S) + 1) / 2 ^ n := by
  intro Ω
  let keys := (randomWord n).iid (Fin k)
  let E (T' : Table) (w : (Fin k → Word) × Session k) := (D w.2).run T' = b ∨ Finds (D w.2) T' w.1 w.2.1
  calc _ = keys.ex fun x => Ω.pr fun T => (D (T.session x)).run T = b := Law.ex_comm ..
    _ ≤ keys.ex fun x => Ω.ex fun T => Ω.pr fun T' => E T' (x, T.session x) :=
      keys.ex_mono fun x => pr_le_pr_independent ((isProduct_randomTable k L).given hP) spares x b
    _ = Ω.ex fun T' => (keys.bind fun x => Ω.map fun T => (x, T.session x)).pr (E T') :=
      (Law.pr_prod (keys.bind fun x => Ω.map fun T => (x, T.session x)) Ω fun w => E w.2 w.1).symm.trans
        (Law.pr_prod' ..)
    _ ≤ Ω.ex fun T' => ((uniformSession k n).pr fun s => (D s).run T' = b) +
        k * (k + 2 * (P.length + S) + 1) / 2 ^ n := Ω.ex_mono_support fun T' hT' => by
      refine ((close_session hk hL hP).symm.pr_le (E T')).trans <| (add_le_add ((Law.pr_or_le ..).trans <|
        add_le_add le_rfl (pr_finds_le hn few (hP.mem_support.1 hT').1)) le_rfl).trans_eq ?_
      simp only [Law.pr_prod, Law.ex_const]
      ring
    _ = _ := by rw [Law.ex_add, Law.ex_const]

/-- **Inequality (7.1),** with a further `k / 2 ^ n`, for an attacker with `S` queries and either of its two outputs. -/
theorem pr_real_le_pr_uniform {S : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hL : n ≤ L) (hP : Possible (randomTable k L) P)
    {D : Session k → Alg Bool} (few : ∀ s, (D s).AtMost S) (b : Bool) :
    let Ω : Law Table := given (randomTable k L) P
    (Ω.ex fun T => (realSession k n T).pr fun s => (D s).run T.answer = b) ≤
      (Ω.ex fun T => (uniformSession k n).pr fun s => (D s).run T.answer = b) +
        k * (k + 2 * (P.length + S) + 1) / 2 ^ n := by
  simpa only [run_byPoints] using
    pr_real_le_pr_uniform_of_spares hk hn hL hP (sparesSession_byPoints D) (fun s => atMost_byPoints (few s)) b

end Fixed

end NikeParties
