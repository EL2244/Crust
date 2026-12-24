import Vrf.Vole.QuantumHide.CipherPins
import Vrf.Vole.Witness.Hide
/-! # Trees from an ideal cipher: players that win the game, and a request that is served -/
noncomputable section
namespace Vrf.Vole.CipherWitness
open Classical Common Common.Subgaussian Gadget Shape Fintype Nizk Qrom
open scoped ENNReal
attribute [local implicit_reducible] hashed hashedFaker
variable {G α : Type} {RG : G → Type}

variable (F : Ciphered)
/-- The tree with the key f(seed) ‖ A. With the identity it is route. -/
def routeBy (f : F.Seed → F.Seed) : (c : (G ⊕ F.More) ⊕ F.Pts) → F.Below RG (Two (Two RG F.MoreAns) F.Ans c)
  | .inr (.node σ p s) => F.route (.inr (.node σ p (f s)))
  | .inr (.leaf σ i j s) => F.route (.inr (.leaf σ i j (f s)))
  | c => F.route c
/-- A call to the world, made by the player. -/
def reach : (c : (G ⊕ F.More) ⊕ F.Pts) → F.Player RG (Two (Two RG F.MoreAns) F.Ans c)
  | .inl (.inl g) => call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.other g)
  | .inl (.inr c) => call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.hash (.inr c))
  | .inr z => call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.hash (.inl z))
/-- Ask for a proof, and accept if one of the seeds k gives the commitment of the hidden leaf of group i. -/
def search {m : ℕ} (k : Fin m → F.Seed) (s : F.R.St) (i : Fin F.G.τ) : F.Player RG Prop := do
  let some π ← call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.prove s ()) | pure True
  (fun t => ∃ a, (t a).1 = π.hidden i) <$> (all fun a => F.route (.inr (.leaf (F.name (s, π.sent)) i (part π.later.c i) (k a)))).via (reach F)
/-- The two games of Hides with one user, no side world, the witness y for each statement that it proves, and the key f(seed) ‖ A. -/
def games (f : F.Seed → F.Seed) (keep : Bool) (y : Bits F.S.Wit × F.R.Say) (s : F.R.St) (p : F.Player (G := Empty) (fun _ => Unit) Prop) : ℝ × ℝ :=
  let p' := p.via F.split
  let wit : Wits (S := F.S) F.R (Two (fun _ : Empty => Unit) F.MoreAns) := fun s' => Core.left (pure (if s' = s then some y else none))
  ((F.world (.fixed fun _ => ())).Pr ((do
      let κ ← sample (unif (Unit → F.z.Key))
      (if keep then Prod.fst <$> p'.serve remember [] else p').via (proving wit fun x => rekeyed (κ ()) x)).via (routeBy F f)),
    (F.world (.fixed fun _ => ())).Pr ((((hashedTells F.faker ⟨fun _ _ => none, fun _ _ _ => none⟩).simulate True p').via wit.answer).via (routeBy F f)))
variable {F}
theorem routeBy_id : routeBy (RG := RG) F id = F.route := by
  funext c; rcases c with c | z
  · rfl
  · cases z <;> rfl
theorem route_still (c) : NoDraw (F.route (RG := RG) c) := by
  have b (σ s x) : NoDraw (F.enc (RG := RG) σ s x) :=
    noDraw_bind (by unfold CipherTree.short; cases F.sent; exacts [noDraw_call _, trivial]) fun _ => noDraw_call _
  rcases c with c | z
  · exact noDraw_call _
  · cases z <;> first
    | exact noDraw_call _
    | exact noDraw_bind (b ..) fun _ => noDraw_bind (b ..) fun _ => noDraw_pure _
    | exact noDraw_map _ (noDraw_all fun _ => b ..)
theorem fixed_routeBy (f t) (q : F.Below RG α) : fixed t (q.via (routeBy F f)) =
    fixed (Math.join (fun c => t (.inl c)) fun z => val t (routeBy F f (.inr z))) q :=
  Math.fixed_via _ _ _ (fun c => by
    rcases c with c | z
    · rfl
    · refine fixed_eq_val _ ?_
      cases z with
      | node σ p s => exact route_still (.inr (.node σ p (f s)))
      | leaf σ i j s => exact route_still (.inr (.leaf σ i j (f s)))
      | _ => exact noDraw_call _) q
/-- A leaf makes calls to the hash for short salts and to the cipher alone. -/
theorem leaf_via {Q : Type} {R : Q → Type} {a b : (c : (G ⊕ F.More) ⊕ F.Pts) → Prog Q R (Two (Two RG F.MoreAns) F.Ans c)}
    (h : ∀ c, a (.inl (.inr c)) = b (.inl (.inr c))) (σ i j s) :
    (F.route (.inr (.leaf σ i j s))).via a = (F.route (.inr (.leaf σ i j s))).via b := by
  simp only [CipherTree.route, all, via_map, via_each, CipherTree.enc, via_bind, CipherTree.short, CipherTree.more, via_call, h]
  cases F.sent <;> simp only [Option.elim, via_call, via_pure, h]
/-- The part of search after the reply, on the hash for short salts and the cipher. -/
def tail {m : ℕ} (k : Fin m → F.Seed) (s : F.R.St) (i : Fin F.G.τ) : Option (Proof F.ops) → Prog (G ⊕ F.More) (Two RG F.MoreAns) Prop
  | none => pure True
  | some π => (fun t => ∃ a, (t a).1 = π.hidden i) <$> all fun a =>
      (F.route (RG := RG) (.inr (.leaf (F.name (s, π.sent)) i (part π.later.c i) (k a)))).via fun | .inl c => call c | .inr _ => pure (Classical.arbitrary _)
theorem search_split {m} (k : Fin m → F.Seed) (s i) : (search (RG := RG) F k s i).via F.split =
    call (R := Ask.Reply (Two RG F.MoreAns) F.Ans _) (.prove s ()) >>= fun o => (tail k s i o).via fun c =>
      call (R := Ask.Reply (Two RG F.MoreAns) F.Ans _) (.other c) := by
  rw [search, via_bind, via_call]
  refine bind_congr fun o => ?_
  cases o
  · rfl
  · simp only [tail, via_map, all, via_each, via_via]
    congr 3; funext a
    refine leaf_via (fun _ => ?_) ..; rfl
theorem fixed_tail {m} (k : Fin m → F.Seed) (s i o t g) : fixed (Math.join (fun c => t (.inl c)) g)
      ((tail (RG := RG) k s i o).via fun c => call (R := Two (Two RG F.MoreAns) F.Ans) (.inl c)) =
    .pure (∀ π ∈ o, ∃ a, (val t (F.route (.inr (.leaf (F.name (s, π.sent)) i (part π.later.c i) (k a))))).1 = π.hidden i) := by
  rw [Math.fixed_via _ _ (fun c => t (.inl c)) (fun _ => rfl), ← Math.fixed_via t (fun c => call (.inl c)) _ fun _ => rfl]
  rcases o with _ | π
  · exact congrArg PMF.pure (by simp)
  · have : ((tail (RG := RG) k s i (some π)).via fun c => call (R := Two (Two RG F.MoreAns) F.Ans) (.inl c)) = (fun t => ∃ a, (t a).1 = π.hidden i) <$>
        all fun a => F.route (RG := RG) (.inr (.leaf (F.name (s, π.sent)) i (part π.later.c i) (k a))) := by
      simp only [tail, via_map, all, via_each, via_via]
      congr 3; funext a
      refine (leaf_via (b := call) (fun _ => ?_) ..).trans (via_self _); rfl
    rw [this]
    refine (fixed_eq_val _ (noDraw_map _ (noDraw_all fun a => route_still (.inr (.leaf _ i _ (k a)))))).trans (congrArg PMF.pure ?_)
    simp only [val_map, val_all, Option.mem_def, Option.some.injEq, forall_eq']
theorem search_plays {m} (k : Fin m → F.Seed) (s i j) : Plays j 0 0 (m * (2 * F.nb)) 1 (search (RG := RG) F k s i) := by
  have e (σ s x) : Brief (F.enc (RG := RG) σ s x) 2 := Brief.bind (a := 1) (b := 1)
    (by unfold CipherTree.short; cases F.sent; exacts [.call _, .pure ..]) fun _ => .call _
  have l (σ j s) : Brief (F.route (RG := RG) (.inr (.leaf σ i j s))) (2 * F.nb) := ((Brief.all fun _ => e ..).map _).mono (by rw [card_fin]; omega)
  have l' (σ j) : Brief (all fun a => F.route (RG := RG) (.inr (.leaf σ i j (k a)))) (m * (2 * F.nb)) :=
    (Brief.all fun a => l σ j (k a)).mono (by rw [card_fin])
  refine ⟨((counting.2.1 _ _ _ _ _ _).2 _ _ _ _ ((counting.2.1 _ _ _ _ _ _).1 (m * (2 * F.nb)) ?_)).1 _ _ _ _ (Nat.zero_le _) le_rfl le_rfl le_rfl, ?_⟩
  · refine lawCalls_mono (lawCalls_bind (Hop.calls_call _ le_rfl) fun o => ?_) (Nat.zero_add _).le
    cases o
    · trivial
    · exact lawCalls_map _ (calls_via_one (o := fun _ => true)
        (fun c => by rcases c with (c | c) | c <;> exact Hop.calls_call _ (Bool.toNat_le _)) (l' ..).2.law)
  · refine lawCalls_bind (b := 0) (Hop.calls_call _ le_rfl) fun o => ?_
    cases o
    · trivial
    · exact lawCalls_map _ (calls_via_zero (fun c => by rcases c with (c | c) | c <;> exact Hop.calls_call _ le_rfl) _)
section Once
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z P : Type} {V : Z → Type} (s : R.St)
/-- One request, and then calls to the side world. -/
def once (q : Option P → Prog G RG α) : Asker RG V R.St Unit P α :=
  call (R := Ask.Reply RG V P) (.prove s ()) >>= fun o => (q o).via fun c => call (R := Ask.Reply RG V P) (.other c)
theorem once_kept (q : Option P → Prog G RG α) (keep : Bool) :
    (if keep then Prod.fst <$> (once (V := V) s q).serve remember [] else once s q) = once s q := by
  cases keep
  · rfl
  · simp only [once, serve_seq, serve_call, remember, serve_via, serve_still, if_true, List.find?_nil, Option.elim_none, _root_.map_bind,
      bind_map_left, Functor.map_map, id_map']
theorem once_real (q : Option P → Prog G RG α) (y pr) : (once (V := V) s q).via (proving (fun s' => pure (if s' = s then some y else none)) pr) =
    own (pr (s, y.2) y.1) >>= fun o => (q o).via fun c => call (R := Two RG V) (.inl c) := by
  simp only [once, via_bind, via_call, via_via, proving, Core.left, via_pure, pure_bind, if_true, Option.elim_some]
theorem once_sim {O : Ops R Z V} {K : Faker O} (T : O.Tells K) (q : Option (Proof O) → Prog G RG α) (y) :
    (T.simulate True (once s q)).via (Wits.answer fun s' => pure (if s' = s then some y else none)) =
    own (O.keep K (s, y.2)) >>= fun m => (q (m.map (·.proof))).via fun c => call (R := Two RG V) (.inl c) := by
  simp only [once, Ops.Tells.simulate, serve_seq, serve_call, Ops.Tells.host, serve_via, serve_still, via_bind, via_map, via_call, via_via,
    Wits.answer, Core.left, via_pure, own, List.find?_nil, _root_.map_bind, bind_assoc, Functor.map_map, id_map', map_pure, pure_bind,
    if_true, Option.map_some]
  exact bind_assoc ..
end Once
theorem hidden_rare {S : Shape} (i : Fin S.τ) {m} (v : Fin m → S.Com) :
    mean (unif S.Draws) (fun d => ind (∃ a, v a = d.2.2.1 i)) ≤ m * (card S.Com : ℝ≥0∞)⁻¹ := by
  simp only [mean_unif_prod, mean_const]
  rw [mean_unif_any _ inferInstance, mean_unif_update i, mean_comm]
  simp only [Function.update_self, mean_const]
  refine le_trans (mean_ind_mono _ fun c _ h => ?_) ((mean_ind_exists_le Finset.univ _ fun a c => c = v a).trans_eq ?_)
  · exact h.imp fun a e => ⟨Finset.mem_univ _, e.symm⟩
  · simp [mean_ind_eq, unif_apply]
section Kit
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {κ : Kit R X} [Fintype (Pt R X)] {ε : ℝ} (ok : κ.H.Ok ε) (g : Tab X R) (i : Fin S.τ)
include ok
theorem real_leaf {k s} {y : Bits S.Wit × R.Say} {π} (h : π ∈ (fixed g (rekeyed (T := κ.T) (e := κ.e) (C := κ.C) (sa := κ.sa) (co := κ.co) k (s, y.2) y.1)).support) :
    ∀ p ∈ π, ∃ x, (g (.leaf (κ.salt g s p.sent) i (part p.later.c i) x)).1 = p.hidden i := by
  intro p hp
  erw [Kit.fixed_rekeyed ok] at h
  obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  simp only [Kit.given, Kit.rest, val_bind, val_map, Option.mem_def, Option.map_eq_some_iff, Kit.front_val] at hp
  obtain ⟨x, -, rfl⟩ := hp
  have a (σ f m say u v c n) : ((val g (κ.C.talk s σ f m say u v)).2 c n).c = c := by simp only [Chain.talk, val_bind, val_pure]
  have b (σ j) : ∃ x, (g (.leaf σ i j x)).1 = (val g (κ.O.commit y.1 σ c)).1.1 i j := by
    simp only [Ops.commit, val_bind, val_pure, val_allD]; exact ⟨_, rfl⟩
  dsimp only
  rw [a]; exact b ..
theorem sim_leaf (x) {m} (v : X.Sent → S.Chal → Fin m → S.Com) : mean (fixed g (κ.O.keep κ.F x))
    (fun y => ind (∀ π ∈ y.map (·.proof), ∃ a, v π.sent π.later.c a = π.hidden i)) ≤ .ofReal κ.F.stuck + m * (card S.Com : ℝ≥0∞)⁻¹ := by
  rw [Kit.fixed_keep ok, mean_bind]
  refine mean_le _ fun r _ => ?_
  rw [← Kit.stuck_eq, Kit.mean_drawn, Kit.keepLaw_eq, mean_bind, ← mean_add_const]
  refine mean_mono _ fun P _ => ?_
  rcases κ.found P with _ | ⟨n, c⟩
  · simp
  simp only [Option.elim_some, mean_bind, mean_map]
  refine le_add_left (mean_le _ fun o _ => (mean_mono _ fun d _ => mean_le _ fun l _ => ind_mono fun a => ?_).trans (hidden_rare i (v r c)))
  have e : (κ.mk' g x r (κ.salt g x.1 r) P n c o d l).proof.later.c = c := by
    simp only [Kit.mk', Ops.Kept.proof, Ops.shown, Ops.look, val_bind, val_pure]
  have := a _ rfl
  rwa [e] at this
end Kit
theorem search_games [Fintype F.Pts] {m} (k : Fin m → F.Seed) (f keep y s i) :
    ((∀ x, ∃ a, k a = f x) → (games F f keep y s (search F k s i)).1 = 1) ∧
    (games F f keep y s (search F k s i)).2 ≤ F.faker.stuck + m / card F.Com := by
  have : Finite F.P := .of_injective (fun a => (.node (Classical.arbitrary _) a default : F.Pts)) fun _ _ e => by injection e
  letI : Fintype F.P := .ofFinite _
  have ok : F.kit.H.Ok _ := Whole.paths_ok (F := F.toWhole) wholeOpens
  simp only [games, world_pin, fixed_routeBy, search_split]
  refine ⟨fun hk => ?_, ?_⟩
  · refine (ENNReal.toReal_eq_one_iff _).2 (le_antisymm (mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_ind_le_one ..)
      (le_mean _ fun D _ => le_mean _ fun E _ => le_mean _ fun g _ => ?_))
    generalize Math.join (Math.join _ _) g = t
    simp only [fixed_bind, Math.fixed_sample, mean_bind]
    refine le_mean _ fun κ _ => ?_
    erw [once_kept (S := F.S) s, once_real (S := F.S) s, fixed_bind, fixed_own, mean_bind]
    refine le_mean _ fun π h => ?_
    erw [fixed_tail, mean_pure]
    refine (ind_pos fun p hp => ?_).ge
    obtain ⟨x, e⟩ := real_leaf ok _ i h p hp
    rw [CipherTree.salt_eq] at e
    exact (hk x).imp fun a e' => by rw [e']; exact e
  · have s0 : 0 ≤ F.faker.stuck := ENNReal.toReal_nonneg
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun D _ => mean_le _ fun E _ => mean_le _ fun g _ => ?_)
    generalize Math.join (Math.join _ _) g = t
    rw [ENNReal.ofReal_add s0 (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    erw [once_sim (S := F.S) s, fixed_bind, fixed_own, mean_bind]
    refine le_trans (mean_mono _ fun _ _ => ?_) (sim_leaf ok _ i (s, y.2) fun r c a => (val t (F.route (.inr (.leaf (F.name (s, r)) i (part c i) (k a))))).1)
    erw [fixed_tail, mean_pure]
    exact le_rfl
variable {keep : Bool} {j μ : ℕ} {crowd : (q d h n : ℕ) → ℝ} {y : Bits F.S.Wit × F.R.Say} {s : F.R.St}
/-- With the key seed ‖ A these are games of Hides. -/
theorem games_le (H : F.Hides keep j μ crowd) (hy : F.R.Holds (s, y.2) y.1 ∧ F.S.cut y.1 ≠ 0) {p q d h n} (hp : Plays j q d h n p) :
    |(games F id keep y s p).1 - (games F id keep y s p).2| ≤ F.bound μ n (Core.work (j * q) d h) (crowd q d h n) := by
  have := H Empty Unit (fun _ => Unit) (.fixed fun _ => ()) (fun s' => pure (if s' = s then some y else none)) (fun _ => ()) p q d h n
    (fun _ _ _ _ _ h => h _) (fun s' => ⟨trivial, fun x e => by
      obtain ⟨rfl, rfl⟩ : s' = s ∧ y = x := by simpa using e
      exact ⟨hy.1, fun _ => hy.2⟩⟩) hp
  rw [← routeBy_id] at this
  unfold games
  convert this
/-- **A player that tries each seed wins.** So no bound on the game is small at that many calls, whatever crowd is. -/
theorem all_seeds (fine : F.Fine) (H : F.Hides keep j μ crowd) (hy : F.R.Holds (s, y.2) y.1 ∧ F.S.cut y.1 ≠ 0) (i : Fin F.G.τ) :
    let h := card F.Seed * (2 * F.nb)
    1 - F.faker.stuck - card F.Seed / card F.Com ≤ F.bound μ 1 h (crowd 0 0 h 1) := by
  intro h
  have := fine.2.2.1
  letI : Fintype F.Pts := .ofFinite _
  have a := search_games (equivFin F.Seed).symm id keep y s i
  have b := games_le H hy (search_plays (equivFin F.Seed).symm s i j)
  rw [a.1 (equivFin F.Seed).symm.surjective, show Core.work (j * (0 : ℕ)) (0 : ℕ) (h : ℕ) = h by simp [Core.work, -Nat.cast_mul]] at b
  linarith [a.2, (abs_le.1 b).2]
/-- **Without the seed in the key the game is lost,** to one request and the calls of one leaf. -/
theorem seedless (fine : F.Fine) (x : F.Seed) (i : Fin F.G.τ) : let p := search F ![x] s i
    Plays j 0 0 (2 * F.nb) 1 p ∧ 1 - F.faker.stuck - 1 / card F.Com ≤ (games F (fun _ => x) keep y s p).1 - (games F (fun _ => x) keep y s p).2 := by
  have := fine.2.2.1
  letI : Fintype F.Pts := .ofFinite _
  have a := search_games ![x] (fun _ => x) keep y s i
  refine ⟨by simpa using search_plays ![x] s i j, ?_⟩
  rw [a.1 fun _ => ⟨0, rfl⟩]
  linarith [a.2, show ((1 : ℕ) : ℝ) / card F.Com = 1 / card F.Com by simp]
/-- Accept if a request gets no proof. -/
def refused (F : Ciphered) (s : F.R.St) : F.Player RG Prop := (· = none) <$> call (R := Ask.Reply RG (Two F.Ans F.MoreAns) _) (.prove s ())
theorem refused_le (fine : F.Fine) (H : F.Hides keep j μ crowd) (hy : F.R.Holds (s, y.2) y.1 ∧ F.S.cut y.1 ≠ 0) (i : Fin F.G.τ) :
    (games F id keep y s (refused F s)).1 ≤ F.faker.stuck + F.bound μ 1 0 (crowd 0 0 0 1) := by
  have := fine.2.2.1
  letI : Fintype F.Pts := .ofFinite _
  have e : search (RG := fun _ : Empty => Unit) F (m := 0) nofun s i = refused F s := bind_congr fun
    | none => congrArg pure (by simp)
    | some _ => (rfl : _ = Prog.ret _).trans (congrArg _ (by simp))
  have a := (search_games (m := 0) nofun id keep y s i).2
  have b := games_le H hy (search_plays (m := 0) nofun s i j)
  rw [e] at a b
  simp only [Core.work, zero_mul, Nat.cast_zero, mul_zero, Real.sqrt_zero, add_zero, zero_div, zero_pow two_ne_zero] at a b
  linarith [(abs_le.1 b).2]
/-- In both instances the statement 1 has a witness, and a request for it is refused with chance 2^-104 at most. With a constant in place of the
seed, 20 calls tell the games apart but for 2^-172. -/
theorem served : ∀ F ∈ [(wide, false), (narrow, true)], ∃ s y, F.1.R.Holds (s, y.2) y.1 ∧
    (games F.1 id F.2 y s (refused F.1 s)).1 ≤ 1 / 2 ^ 104 ∧ ∃ p, Plays 1 0 0 20 1 p ∧
      1 - 1 / 2 ^ 172 ≤ (games F.1 (fun _ => default) F.2 y s p).1 - (games F.1 (fun _ => default) F.2 y s p).2 := by
  have key (F : Ciphered) (keep μ crowd s) (y : Bits F.S.Wit × F.R.Say) (fine : F.Fine) (H : F.Hides keep 1 μ crowd)
      (hy : F.R.Holds (s, y.2) y.1 ∧ F.S.cut y.1 ≠ 0) (i : Fin F.G.τ) (hμ : μ = 2 ∨ μ = 3) (hS : card F.Seed = 2 ^ 128) (hh : F.h = 2 ^ 10)
      (nb : F.nb = 10) (hC : card F.Com = 2 ^ 256) (hc : F.clash μ ≤ 1 / 2 ^ 106) (hm : F.classes ≤ 1 / 2 ^ 118)
      (hs : F.faker.stuck ≤ 1 / 2 ^ 173) (hk : crowd 0 0 0 1 ≤ 1 / 2 ^ 110) : ∃ s y, F.R.Holds (s, y.2) y.1 ∧
      (games F id keep y s (refused F s)).1 ≤ 1 / 2 ^ 104 ∧ ∃ p, Plays 1 0 0 20 1 p ∧
        1 - 1 / 2 ^ 172 ≤ (games F (fun _ => default) keep y s p).1 - (games F (fun _ => default) keep y s p).2 := by
    have a := seedless (j := 1) (keep := keep) (y := y) (s := s) fine default i
    rw [nb, hC] at a
    refine ⟨s, y, hy.1, (refused_le fine H hy i).trans ?_, _, a.1, le_trans ?_ a.2⟩
    · have e : ((F.h * 1).choose (μ + 1) : ℝ) / card F.Seed ^ μ ≤ 1 / 2 ^ 110 := by
        have : ((F.h * 1).choose (μ + 1) : ℝ) ≤ (2 ^ 10) ^ (μ + 1) := by rw [hh]; exact_mod_cast Nat.choose_le_pow ..
        rw [hS]
        refine (div_le_div_of_nonneg_right this (by positivity)).trans ?_
        rcases hμ with rfl | rfl <;> norm_num
      simp only [Ciphered.bound, zero_mul, Real.sqrt_zero, Nat.cast_one]
      norm_num at e hc hm hs hk ⊢; linarith
    · norm_num at hs ⊢; linarith
  have hy : (Real.rel (K := Math.Gf 128) (.inr 0 : Empty ⊕ Fin 840)).Holds ((1 : Math.Gf 128), Real.say _) 1 ∧ start.S.cut 1 ≠ 0 :=
    ⟨Real.holds_one _, fun e => one_ne_zero (congrFun e 0)⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨a, -, b, c, d⟩ := wide_hides
  obtain ⟨a', -, -, b', c', d'⟩ := narrow_hides 1
  exact ⟨key wide false 2 _ _ (1, Real.say _) (premises _ _ _ _ ((Real.card_bits 96).trans_le (by norm_num)) (.keyed () 0) trivial _).1 a hy (0 : Fin 11)
      (.inl rfl) (Real.card_bits _) rfl rfl (Real.card_bits _) b c d (by norm_num [Core.work]),
    key narrow true 3 _ _ (1, Real.say _) (premises _ _ _ _ (Real.card_bits 108).le .fresh trivial _).1 a' hy (0 : Fin 11)
      (.inr rfl) (Real.card_bits _) rfl rfl (Real.card_bits _) b' c' d' (by norm_num [Nat.choose])⟩
end Vrf.Vole.CipherWitness
