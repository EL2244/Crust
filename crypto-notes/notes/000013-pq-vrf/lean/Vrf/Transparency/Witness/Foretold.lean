import Vrf.Transparency.Witness.Cascade
/-! # Witnesses for the simulator of the cascade -/
noncomputable section
namespace Vrf.Transparency.Cascade.Small
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
open scoped ENNReal

/-! ## A key that can be searched -/
variable (K U V : Type) [Fintype K] [Nonempty K] [Fintype U] [Fintype V] [Nonempty V]
/-- The value of `u` is the oracle's answer at the secret key and `u`, and a proof is the value. One call tests a guess at the key. -/
@[reducible] def keyed : Scheme (K × U) fun _ => V :=
  { PK := Unit, In := U, Out := V, Proof := V, SK := K, Aux := Unit, Leak := Unit, keygen := ((), ·) <$> sample (unif K),
    eval := fun _ k u => some <$> call (k, u), verify := fun _ _ v => pure (some v),
    prove := fun _ k u _ => (fun v => ((some v, ()), k)) <$> call (k, u) }
/-- The oracle is a uniform function. -/
def uniform : Env (K × U) fun _ => V := table (unif (K → U → V)) fun G x => G x.1 x.2
variable {K U V} {asked : Bool}
abbrev guesses : K × U ⊕ (One (keyed K U V) asked).guessing.Ask → Bool := (· matches .inr (.act (.inr _)))
def Right (T : U → V) (l : (One (keyed K U V) asked).guessing.Log) : Prop :=
  ∃ c l', ⟨.act (.inr c), ()⟩ :: l' <:+ l ∧ Fresh l' c.1 ∧ T c.1.2 = c.2
omit [Fintype U] [Fintype V] [Nonempty V] in
theorem right_cons {T : U → V} {l : (One (keyed K U V) asked).guessing.Log} {a} (h : Right T (a :: l)) :
    Right T l ∨ ∃ c, a = ⟨.act (.inr c), ()⟩ ∧ Fresh l c.1 ∧ T c.1.2 = c.2 := by
  obtain ⟨c, l', s, f⟩ := h
  rcases List.suffix_cons_iff.1 s with e | s
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact .inr ⟨c, rfl, f⟩
  · exact .inl ⟨c, l', s, f⟩
omit [Fintype U] [Fintype V] [Nonempty V] in
theorem judged (g : K × U → V) (k l) : fixed g ((One (keyed K U V) asked).foretells () (fun _ => (), fun _ => (k, k), l)) True =
    ind (Right (fun u => g (k, u)) l) := by
  rw [System.foretells, fixed_anyOf g _ (fun | ⟨.act (.inr c), _⟩ :: l => Fresh l c.1 ∧ g (k, c.1.2) = c.2 | _ => False), ← mean_ind_true, mean_pure]
  · refine ind_congr ⟨?_, fun ⟨c, l', s, f⟩ => ⟨_, (List.mem_tails ..).2 s, f⟩⟩
    rintro ⟨_ | ⟨⟨e | (a | c) | p, r⟩, l'⟩, m, f⟩
    on_goal 4 => exact ⟨c, l', (List.mem_tails ..).1 m, f⟩
    all_goals exact f.elim
  rintro (_ | ⟨⟨e | (a | c) | p, r⟩, l'⟩) -
  on_goal 4 => simp only [fixed_map, fixed_call, PMF.pure_map, Option.some.injEq]
  all_goals rfl
def full (W : U → Option V) (T : U → V) (u : U) : V := (W u).getD (T u)
theorem read_full (W : U → Option V) (u) (F : V → (U → V) → ℝ≥0∞) : mean (unif (U → V)) (fun T => F (full W T u) (full W T)) =
    mean ((W u).elim (unif V) .pure) fun v => mean (unif (U → V)) fun T => F v (full (update W u (some v)) T) := by
  rcases w : W u with _ | v
  · rw [← mean_unif_update u, mean_comm]
    refine mean_congr _ fun v _ => mean_congr _ fun T _ => ?_
    congr 1
    · simp [full, w]
    · funext u'; by_cases q : u' = u <;> simp [full, q, w]
  · simp only [Option.elim, mean_pure, ← w, update_eq_self]; simp only [full, w, Option.getD]
/-- Against `m` oracle calls and `h` guesses, with any number of requests and theft of the key. -/
theorem keyed_hard (B : (One (keyed K U V) asked).guessing.Player Unit) {m h : ℕ} (hm : ∀ k, Law.Calls Sum.isLeft (B k) m)
    (hh : ∀ k, Law.Calls guesses (B k) h) :
    (One _ asked).guessing.chance (uniform K U V) (One _ asked).foretells B ≤ m / Fintype.card K + h / Fintype.card V := by
  let one := One (keyed K U V) asked
  let val (G : K → U → V) (p : Prog _ (Two (fun _ => V) one.guessing.Reply) Unit) (l) (k) (T : U → V) := fixed (fun x => update G k T x.1 x.2)
    (p.serve one.guessing.host (fun _ => (), fun _ => (k, k), l) >>= fun r => one.foretells r.1 r.2) True
  have key (G p m h W l) (hm : Law.Calls Sum.isLeft p m) (hh : Law.Calls guesses p h) (i : ∀ u, W u ≠ none → ¬ Fresh l (0, u)) :
      mean (unif (U → V)) (fun T => mean (unif K) fun k => val G p l k (full W T)) ≤ mean (unif (U → V)) (fun T => ind (Right (full W T) l)) +
        (m * (Fintype.card K : ℝ≥0∞)⁻¹ + h * (Fintype.card V : ℝ≥0∞)⁻¹) := by
    induction p generalizing m h W l with
    | ret a => exact le_add_right (mean_mono _ fun T _ => mean_le _ fun k _ => (judged _ k l).trans_le (by simp only [update_self]; rfl))
    | draw d p ih =>
      simp only [val, Prog.serve, Prog.draw_seq, fixed, ← mean_ind_true, mean_bind] at ih ⊢
      simp only [mean_comm (unif K) d]
      rw [mean_comm]; exact mean_le _ fun b x => ih b m h W l (hm b x) (hh b x) i
    | ask c p ih =>
      have read (u) (r : V → _) (a : V → _) (n : ∀ v c, a v ≠ ⟨.act (.inr c), ()⟩) (shut : ∀ v e, Fresh (a v :: l) e → Fresh l e ∧ e ≠ (0, u))
          (e : ∀ k T, val G (.ask c p) l k T = val G (p (r (T u))) (a (T u) :: l) k T) :
          mean (unif (U → V)) (fun T => mean (unif K) fun k => val G (.ask c p) l k (full W T)) ≤
            mean (unif (U → V)) (fun T => ind (Right (full W T) l)) + (m * (Fintype.card K : ℝ≥0∞)⁻¹ + h * (Fintype.card V : ℝ≥0∞)⁻¹) := by
        refine (mean_congr _ fun T _ => mean_congr _ fun k _ => e k (full W T)).trans_le ?_
        rw [read_full W u fun v T => mean (unif K) fun k => val G (p (r v)) (a v :: l) k T, read_full W u fun _ T => ind (Right T l), ← mean_add_const]
        refine mean_mono _ fun v _ => (ih _ _ _ _ _ (hm.2 _) (hh.2 _) fun u' w f => ?_).trans (add_le_add (mean_mono _ fun T _ => ind_mono fun w =>
          (right_cons w).resolve_right fun ⟨c, e, _⟩ => n v c e) (by gcongr <;> exact Nat.sub_le ..))
        by_cases q : u' = u
        exacts [(shut v _ f).2 (by rw [q]), i u' (by rwa [update_of_ne q] at w) (shut v _ f).1]
      rcases c with ⟨k', x⟩ | ⟨j, u⟩ | ((⟨j, u, a⟩ | j) | ⟨⟨j, u⟩, v⟩) | q
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hm.1)
        refine (mean_mono _ (g' := fun T => mean (unif K) (fun k => val G (p (G k' x)) l k (full W T)) + (Fintype.card K : ℝ≥0∞)⁻¹) fun T _ => ?_).trans ?_
        · rw [← unif_apply k', ← mean_ind_eq, ← mean_add]
          refine mean_mono _ fun k _ => ?_
          by_cases q : k = k'
          · rw [ind_pos q]; exact (PMF.coe_le_one ..).trans le_add_self
          · exact le_add_right (le_of_eq (by rw [← update_of_ne (Ne.symm q) (full W T) G]; rfl))
        · rw [mean_add_const]
          refine (add_le_add_left (ih _ m h W l (hm.2 _) (hh.2 _) i) _).trans_eq (by push_cast; ring)
      · obtain rfl := Subsingleton.elim j 0
        exact read u some (fun v => ⟨.output (0, u), some v⟩) (fun _ _ => nofun) (fun _ _ => fresh_output.1) fun k T => by
          simp only [val, Prog.serve, ← Prog.bind_eq, System.host, one, fixed_seq, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, update_self]
      · obtain rfl := Subsingleton.elim j 0
        exact read u (fun v => (some v, ())) (fun v => ⟨.act (.inl (.prove 0 u a)), (some v, ())⟩) (fun _ _ => nofun)
          (fun _ _ f => ⟨(fresh_act.1 f).1, fun q => f.1 ⟨_, List.suffix_refl _, .inr ⟨u, a, q ▸ .head _, .inl (by rw [q])⟩⟩⟩) fun k T => by
          simp only [val, Prog.serve, ← Prog.bind_eq, System.host, one, fixed_seq, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, update_self, update_eq_self]
      · obtain rfl := Subsingleton.elim j 0
        refine le_add_right (mean_mono _ fun T _ => mean_le _ fun k _ => ?_)
        change fixed _ ((p (some k)).serve _ (_, _, ⟨.act (.inl (.corrupt 0)), some k⟩ :: l) >>= _) True ≤ _
        rw [fixed_seq, ← mean_ind_true, mean_bind, fixed_serve]
        refine mean_le _ fun r x => ?_
        refine Exists.elim (lawWith_inv (Inv := fun s : one.guessing.State => ∃ L, s = (fun _ => (), fun _ => (k, k), L) ∧
          (∀ e, ¬ Fresh L e) ∧ (Right (full W T) L → Right (full W T) l)) ?_ _ ⟨_, rfl, fun e f => f.1 ⟨_, List.suffix_refl _,
            .inl ⟨_, by rw [Subsingleton.elim e.1 0]; exact List.suffix_refl _, trivial⟩⟩, fun w => (right_cons w).resolve_right fun ⟨_, e, _⟩ => nomatch e⟩ r x) fun L ⟨e, o, w⟩ => ?_
        swap; · rw [mean_ind_true, e]; exact (judged _ k L).trans_le (ind_mono fun b => w (by simpa only [update_self] using b))
        rintro (x | e | ((⟨j, u, a⟩ | j) | c) | q) _ ⟨L, rfl, o, w⟩ r x
        on_goal 6 => exact q.elim
        all_goals simp only [System.host, one, fixed_map, fixed_call, fixed_pure, PMF.pure_map, PMF.mem_support_pure_iff, update_eq_self] at x; subst x
        exacts [⟨L, rfl, o, w⟩, ⟨_, rfl, fun e f => o e (fresh_output.1 f).1, fun b => w ((right_cons b).resolve_right fun ⟨_, e, _⟩ => nomatch e)⟩,
          ⟨_, rfl, fun e f => o e (fresh_act.1 f).1, fun b => w ((right_cons b).resolve_right fun ⟨_, e, _⟩ => nomatch e)⟩,
          ⟨_, rfl, fun e f => o e (fresh_act.1 f).1, fun b => w ((right_cons b).resolve_right fun ⟨_, e, _⟩ => nomatch e)⟩,
          ⟨_, rfl, fun e f => o e (fresh_act.1 f).1, fun b => w ((right_cons b).resolve_right fun ⟨_, _, f, _⟩ => o _ f)⟩]
      · obtain rfl := Subsingleton.elim j 0
        obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from hh.1)
        refine (ih () m h W (⟨.act (.inr ((0, u), v)), ()⟩ :: l) (hm.2 _) (hh.2 _) fun u w f => i u w (fresh_act.1 f).1).trans
          ((add_le_add_left (show _ ≤ mean (unif (U → V)) (fun T => ind (Right (full W T) l)) + (Fintype.card V : ℝ≥0∞)⁻¹ from ?_) _).trans_eq
            (by push_cast; ring))
        refine (mean_mono _ fun T _ => (ind_mono fun w => (right_cons w).imp_right (c := W u = none ∧ T u = v) ?_).trans (ind_or_le ..)).trans
          ((mean_add ..).trans_le (add_le_add_right ?_ _))
        · rintro ⟨_, ⟨⟩, f, e⟩
          have : W u = none := by_contra fun h => i _ h f
          exact ⟨this, by simpa [full, this] using e⟩
        · rw [← mean_unif_update u]
          refine mean_le _ fun k _ => (mean_mono _ fun v _ => ind_mono fun h => (update_self ..).symm.trans h.2).trans ?_
          rw [mean_ind_eq, unif_apply]
      · exact q.elim
  have pos (X : Type) [Fintype X] [Nonempty X] (n : ℕ) : n * (Fintype.card X : ℝ≥0∞)⁻¹ = .ofReal (n / Fintype.card X) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ← pos, ← pos, uniform, Math.law_table, ← mean_ind_true, mean_bind]
  have e {β : Type} (b : β) : (Fin.cons b Fin.elim0 : Fin 1 → β) = fun _ => b := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  refine (mean_congr _ (g' := fun G => mean (unif K) fun k => val G (B fun _ => ()) [] k (G k)) fun G _ => ?_).trans_le ?_
  · refine (mean_bind ..).trans (mean_congr _ fun k _ => ?_)
    change mean (fixed _ ((B fun i => ((Fin.cons ((), k) Fin.elim0 : Fin 1 → _) i).1).serve one.guessing.host (_, fun i =>
      (((Fin.cons ((), k) Fin.elim0 : Fin 1 → _) i).2, ((Fin.cons ((), k) Fin.elim0 : Fin 1 → _) i).2), []) >>= _)) ind = _
    simp only [e, val, update_eq_self, mean_ind_true]; rfl
  rw [mean_comm, mean_congr _ fun k _ => (mean_unif_update k _).symm, mean_comm]
  refine mean_le _ fun G _ => ?_
  rw [mean_comm]
  simp only [val, update_self, update_idem]
  exact (key G _ m h (fun _ => none) [] (hm _) (hh _) fun _ h => absurd rfl h).trans_eq (by simp [Right])
/-- **The error is linear in the calls.** With the generation in the hash, against `m` oracle calls, `h` calls of `H` and `n` insertions
and lookups, the simulator errs by at most `N (m + 6nN)/|K| + N h/|V|` and the birthday term. -/
theorem linear [Nonempty U] (N) [NeZero N] (asked) (A : Attacker (keyed K U V) N (Fin N)) (m h n : ℕ)
    (hm : ∀ k, Law.Calls (· matches .pass _) (A k) m) (hh : ∀ k, Law.Calls (· matches .hash _) (A k) h)
    (hn : ∀ k, Law.Calls (fun | .insert _ | .lookup .. => true | _ => false) (A k) n) :
    |real asked (fun j _ => j) (unif U) false (plain A) (uniform K U V) -
      (Keys _ N asked).real (uniform K U V) (simulated asked (fun j _ => j) (unif U) A)| ≤
      N * ((m + 6 * n * N) / Fintype.card K + h / Fintype.card V) + (h + 3 * n * N) ^ 2 / 2 / Fintype.card U := by
  have same {o o' : Calls (keyed K U V) N (Fin N) → Bool} {m} (h : ∀ k, Law.Calls o (A k) m) (e : ∀ c, o c = o' c) (k) : Law.Calls o' (A k) m :=
    funext e ▸ h k
  have c : clash (S := keyed K U V) (N := N) asked (fun j _ => j) (uniform K U V) = 0 :=
    Nizk.pr_zero _ (Hop.leaves_map _ fun _ => not_not.2 fun _ _ => id)
  refine (simulation _ _ _ _ N asked _ _ A (uniform K U V) (1 / Fintype.card U) h n (whole_tabled (whole_table ..) _) (fun _ _ _ => ⟨fun _ => trivial, fun _ => nofun⟩)
    (fun a => by simp) (same hh fun c => by cases c <;> rfl) (same hn fun c => by cases c <;> rfl)).trans ?_
  rw [c, add_zero]
  refine add_le_add ((Finset.sum_le_sum fun t _ => keyed_hard _ (h := h) (fun pk => ((foretellerCounts _ _ _ _ N asked _ _ A t pk n m 0 1).2
    (same hn fun c => by cases c <;> rfl)).2.2 ⟨fun _ _ => trivial, fun _ _ _ => ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
    (same hm fun c => by cases c <;> rfl)) fun pk => ?_).trans_eq (by simp [mul_add])) (by rw [mul_one_div])
  have := (foretellerCounts _ _ _ _ N asked (fun j _ => j) (unif U) A t pk n h 0 1).1 (same hh fun c => by cases c <;> rfl)
  convert this using 2 with c
  rcases c with _ | _ | (_ | _) | _ <;> rfl

/-! ## Which guesses count -/
/-- Insert a name, make the calls `l`, hash the name with its public value, steal the key, and compare the labels. -/
def checks (l : List (Calls (known (some ())) 1 Unit)) : Attacker (known (some ())) 1 Unit := fun _ => do
  let y : Option (Fin 16) ← call (Call.insert 0); l.forM fun c => (fun _ => ()) <$> call c
  let y' : Fin 16 ← call (Call.hash ((), 0, some ())); let _ ← call (Call.steal 0); pure (y = some y')
/-- **The term is needed, and it counts guesses in time alone.** With a public value the attacker gains 15/16 where the birthday term
is 1/2, and the predictor wins although the key is stolen later. After a lookup or a theft the same guess does not count. -/
theorem inTime (asked) : let S := known (some ()); let μ := unif (Fin 16)
    let w l := (One S asked).guessing.chance .closed (One S asked).foretells (foreteller asked (fun _ => id) μ (checks l) 0)
    real asked (fun _ => id) μ false (plain (checks [])) .closed - (Keys S 1 asked).real .closed (simulated asked (fun _ => id) μ (checks [])) = 15 / 16 ∧
    w [] = 1 ∧ w [.lookup 0 fun _ => ()] = 0 ∧ w [.steal 0] = 0 := by
  have agree (y : Fin 16) : mean (unif (Fin 16)) (fun y' => ind (y = y')) = 16⁻¹ := by
    simp only [eq_comm (a := y)]; exact (mean_ind_eq ..).trans (by simp)
  refine ⟨?_, Nizk.pr_one _ ?_, Nizk.pr_zero _ ?_, Nizk.pr_zero _ ?_⟩
  · have a : real asked (fun _ => id) (unif (Fin 16)) false (plain (checks [])) .closed = 1 := by
      refine Nizk.pr_one _ ?_
      simp [System.bare, Quantum.Code.run, each, play, run, plain, checks, front, back, step, aside, chain, last, ask, Core.left, Core.right, call,
        sample, Prog.serve, Prog.via, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves, Prog.pure_eq, keeps]
    have b : (Keys (known (some ())) 1 asked).bare.run (simulated asked (fun _ => id) (unif (Fin 16)) (checks [])) () =
        sample (unif (Fin 16)) >>= fun y => (y = ·) <$> sample (unif (Fin 16)) := by
      simp [System.bare, Quantum.Code.run, each, simulated, checks, aside, leaks, simulator, learn, patched, chain, last, ask, Core.left, Core.right,
        call, sample, Prog.serve, Prog.via, Prog.bind_eq, Prog.bind, Prog.map_eq, Prog.pure_eq, keeps]
    rw [a, System.real, b, Env.closed, fixed_pr, fixed_seq, ← mean_ind_true, mean_bind]
    simp only [fixed_map, fixed_sample, mean_map, agree, mean_const]
    norm_num
  all_goals simp [System.game, System.host, System.foretells, System.hands, anyOf, Fresh, Opened, acts, Scheme.seat, Scheme.stands, Quantum.Code.run, each,
    foreteller, telling, relay, checks, aside, leaks, simulator, learn, patched, chain, step, last, ask, Core.left, Core.right, call, sample,
    Prog.serve, Prog.via, Prog.bind_eq, Prog.bind, Prog.map_eq, Leaves, Prog.pure_eq, keeps]
end Vrf.Transparency.Cascade.Small
