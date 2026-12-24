import Vrf.Hash.Secrecy.Proof.Chain
/-! # The Merkle table -/
noncomputable section
namespace Vrf.Hash.Secrecy.Table
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay
variable {X Msg : Type} {e : Point Table.Key Half Msg ↪ X} {h n : ℕ} {strict : Bool}

theorem tree_inj {k k' : ℕ} (a : k < 2 * 2 ^ h) (b : k' < 2 * 2 ^ h) (x : tree h k = tree h k') : k = k' := by
  unfold tree at x
  split_ifs at x with c d
  · exact congrArg Fin.val (Name.inner.inj x)
  · have := congrArg Fin.val (Name.leaf.inj x)
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
theorem tree_leaf (c : Fin (2 ^ h)) : tree h (2 ^ h + c) = .leaf c := by
  rw [tree, dif_neg (by omega)]; congr 1; exact Fin.ext (by simp)
theorem tree_pub (u k) : (u, tree h k) ∈ (family e h n strict).pub := by
  unfold tree; split_ifs; exacts [.inr (.inr ⟨_, rfl⟩), .inr (.inl ⟨_, rfl⟩)]
theorem rank_tree (u : Fin n) {k : Fin (2 ^ h)} {k' : ℕ} (a : k < k') :
    (family e h n strict).rank (u, tree h k') < (family e h n strict).rank (u, .inner k) := by
  have := k.2
  unfold tree; split_ifs <;> simp only [family] <;> omega
theorem card_names : Fintype.card (Fin n × Name h) ≤ n * (3 * 2 ^ h + 2) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  refine Nat.mul_le_mul_left _ ((Fintype.card_le_of_surjective
    (fun x : Bool ⊕ Fin (2 ^ h) ⊕ Fin (2 ^ h) ⊕ Fin (2 ^ h) => x.elim (cond · Name.seed .salt) (Sum.elim .secret (Sum.elim .leaf .inner)))
    fun | .seed => ⟨.inl true, rfl⟩ | .salt => ⟨.inl false, rfl⟩ | .secret c => ⟨.inr (.inl c), rfl⟩
        | .leaf c => ⟨.inr (.inr (.inl c)), rfl⟩ | .inner k => ⟨.inr (.inr (.inr k)), rfl⟩).trans ?_)
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; exact le_of_eq (by ring)
theorem salt_key (v : Values h n) (u) : (key v u).salt = cut 16 (v (u, .salt)) := Hash.Table.salt_append ..
theorem ix_fin (hh : h ≤ 32) {c c' : Fin (2 ^ h)} (a : ix c = ix c') : c = c' :=
  Fin.ext (ix_inj (c.2.trans_le (Nat.pow_le_pow_right (by decide) hh)) (c'.2.trans_le (Nat.pow_le_pow_right (by decide) hh)) a)
/-- Where the salts differ, a point names one secret. -/
theorem hidden (hh : h ≤ 32) (hn : n ≤ 2 ^ 128) :
    (family e h n strict).Hidden (fun v => Injective fun u => (key v u).salt) (1 / 2 ^ 128) := by
  refine ⟨by positivity, fun S w x => ?_⟩
  have tp (u k) : (family e h n strict).Known S (u, tree h k) := .pub (tree_pub u k)
  have sp (u) : (family e h n strict).Known S (u, .salt) := .pub (.inl rfl)
  by_cases c : ∃ y, e (.salt y) = x ∨ ∃ i, e (.secret y i) = x
  · obtain ⟨y, c⟩ := c
    refine le_trans (pr_mono _ fun u ⟨_, _, a, l, no, p⟩ => ?_) ((pr_guess_of spread_node ((family e h n strict).Known S) w
      (fun u : Fin n => (u, .seed)) y).trans (by
        have : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
        rw [Fintype.card_fin]; linarith))
    · rcases c with rfl | ⟨i, rfl⟩ <;> rcases a with ⟨u, _ | _ | _ | _ | _⟩ | ⟨u, c, m⟩ <;> first
        | exact l.elim
        | (cases e.injective p; done)
        | (refine ⟨u, fun k => no (by rintro _ rfl; exact k), ?_⟩; injection e.injective p)
  by_cases d : ∃ (u : Fin n) (c : Fin (2 ^ h)) (y : Half), e (.leaf (cut 16 (w (u, .salt))) (ix c) y) = x ∨
      ∃ k j m, k.salt = cut 16 (w (u, .salt)) ∧ e (.output k (ix c) j y m) = x
  · obtain ⟨u₀, c₀, y, d⟩ := d
    refine le_trans (pr_mono _ fun u ⟨_, i, a, l, no, p⟩ => ?_) ((pr_guess_of spread_half ((family e h n strict).Known S) w
      (fun _ : Unit => (u₀, .secret c₀)) y).trans (by simp))
    simp only [salt_key, mix_on (sp _)] at i
    rcases d with rfl | ⟨k, j, m, d, rfl⟩ <;> rcases a with ⟨u', _ | _ | _ | c | _⟩ | ⟨u', c, m⟩ <;>
      first | exact l.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    · obtain ⟨a, b, f⟩ := Point.leaf.inj (e.injective p)
      rw [mix_on (sp _)] at a
      obtain rfl := i a; obtain rfl := ix_fin hh b
      exact ⟨(), fun k => no (by rintro _ (rfl | rfl); exacts [sp _, k]), f⟩
    · obtain ⟨a, b, -, f, -⟩ := Point.output.inj (e.injective p)
      rw [← a, salt_key, mix_on (sp _)] at d
      obtain rfl := i d; obtain rfl := ix_fin hh b
      exact ⟨(), fun k => no (by rintro _ (rfl | rfl | rfl); exacts [sp _, tp _ _, k]), f⟩
  refine (pr_none _ fun u ⟨_, _, a, l, no, p⟩ => ?_).trans_le (by positivity)
  rcases a with ⟨u', _ | _ | _ | c' | k⟩ | ⟨u', c', m⟩
  · exact l
  · exact c ⟨_, .inl p⟩
  · exact c ⟨_, .inr ⟨_, p⟩⟩
  · exact d ⟨u', c', _, .inl (by rw [← mix_on (w := w) (u := u) (sp u')]; exact p)⟩
  · exact no (by rintro _ (rfl | rfl) <;> exact tp ..)
  · exact d ⟨u', c', _, .inr ⟨_, _, _, by rw [salt_key, mix_on (sp _)], p⟩⟩
theorem ok_of (hh : h ≤ 32) {ε δ : ℝ} (r : (family e h n strict).Rare ε)
    (H : (family e h n strict).Hidden (fun _ => True) δ) : (family e h n strict).Ok ε δ where
  nonneg := H.1
  reads a v v' x := by rcases a with ⟨u, _ | _ | _ | _ | _⟩ | ⟨u, c, m⟩ <;> simp_all [family, key]
  below i l j hj := by
    rcases i with ⟨u, _ | _ | _ | _ | k⟩
    · exact l.elim
    · obtain rfl := hj; exact Nat.one_pos
    · obtain rfl := hj; exact Nat.one_pos
    · rcases hj with rfl | rfl <;> exact Nat.one_lt_two
    · have : k.1 ≠ 0 := l
      rcases hj with rfl | rfl <;> exact rank_tree u (by omega)
  apart v a b g la lb p := by
    have i : ∀ i j, v i = v j ↔ i = j := fun _ _ => g.1.eq_iff
    rcases a with ⟨u, _ | _ | c | c | k⟩ | ⟨u, c, m⟩ <;> rcases b with ⟨u', _ | _ | c' | c' | k'⟩ | ⟨u', c', m'⟩ <;>
      first | exact la.elim | exact lb.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    all_goals replace p := e.injective p
    · rw [show u = u' by simpa [i] using p]
    · obtain ⟨a, b⟩ := Point.secret.inj p
      rw [show u = u' by simpa [i] using a, ix_fin hh b]
    · obtain ⟨a, b, f⟩ := Point.leaf.inj p
      obtain rfl := ix_fin hh b
      have := g.2
      cases strict
      exacts [by rw [this c (Prod.ext a f)], by rw [this a]]
    · obtain ⟨a, b⟩ := Prod.mk.inj ((i ..).1 (Point.parent.inj p).1)
      have := tree_inj (by have := k.2; omega) (by have := k'.2; omega) b
      rw [a, show k = k' from Fin.ext (by omega)]
    · obtain ⟨a, b, -, -, f⟩ := Point.output.inj p
      have := congrArg Table.Key.root a
      simp only [key, Hash.Table.root_append, i] at this
      rw [(Prod.mk.inj this).1, ix_fin hh b, f]
  rare := r
  hidden S w x := le_trans (pr_mono _ fun _ a => ⟨a.1, trivial, a.2⟩) (H.2 S w x)
theorem rare_all {ε : ℝ} (P : Values h n → Prop) (hP : ∀ v, Injective v → P v → (family e h n strict).good v)
    (r : ({ family e h n strict with good := P } : Family ..).Rare ε) :
    (family e h n strict).Rare ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + ε) := by
  refine le_trans (pr_mono _ fun v a => (Classical.em (Injective v)).symm.imp_right fun b c => a (hP v b c))
    ((pr_or_le _ _ _).trans (add_le_add ((pr_birthday spread_node id injective_id).trans ?_) r))
  have : (Fintype.card (Fin n × Name h) : ℝ) ≤ n * (3 * 2 ^ h + 2) := by exact_mod_cast card_names
  rw [show ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 : ℝ) = (n * (3 * 2 ^ h + 2)) ^ 2 / 2 * (1 / 2 ^ 256) by rw [pow_succ 2 256]; ring]
  gcongr
theorem rare_strict : (family e h n true).Rare ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129) :=
  rare_all (fun v => Injective fun u => cut 16 (v (u, .salt))) (fun _ a b => ⟨a, b⟩)
    ((pr_birthday spread_half (fun u : Fin n => (u, Name.salt)) fun _ _ a => congrArg Prod.fst a).trans (by simp; linarith))
theorem rare_loose : (family e h n false).Rare (((n * (3 * 2 ^ h + 2)) ^ 2 + n ^ 2 * 2 ^ h) / 2 ^ 257) := by
  rw [add_div]
  refine rare_all (fun v => ∀ c, Injective fun u => (cut 16 (v (u, .salt)), cut 16 (v (u, .secret c)))) (fun _ a b => ⟨a, b⟩)
    (le_trans (pr_mono _ fun v a => by simpa using a) ((pr_exists_le _ Finset.univ _ fun c _ => pr_birthday₂ spread_half
      (fun u : Fin n => (u, Name.salt)) (fun u => (u, .secret c)) (fun _ _ a => congrArg Prod.fst a)
      (fun _ _ a => congrArg Prod.fst a) fun _ _ a => by cases a).trans (le_of_eq ?_)))
  rw [pow_succ 2 256]; simp; ring
section
variable {g : X → Node} {z v : Values h n} (sol : (family e h n strict).Solves g z v) (u : Fin n)
include sol
theorem seed_eq : v (u, .seed) = z (u, .seed) := (sol _).trans (if_neg id)
theorem salt_eq : v (u, .salt) = g (e (.salt (v (u, .seed)))) := (sol _).trans (if_pos trivial)
theorem secret_eq (c : Fin (2 ^ h)) : Hash.Table.secret (M := Id) (g ∘ e) (v (u, .seed)) c = cut 16 (v (u, .secret c)) :=
  congrArg (cut 16 ·) ((sol (u, .secret c)).trans (if_pos trivial)).symm
theorem leaf_eq (c) (hc : c < 2 ^ h) :
    Hash.Table.leaf (M := Id) (g ∘ e) (v (u, .seed)) (cut 16 (v (u, .salt))) c = v (u, tree h (2 ^ h + c)) := by
  rw [tree_leaf ⟨c, hc⟩]
  exact (congrArg (fun x => g (e (.leaf _ _ x))) (secret_eq sol u ⟨c, hc⟩)).trans ((sol (u, .leaf ⟨c, hc⟩)).trans (if_pos trivial)).symm
theorem inner_eq (k) (a : k ≠ 0) (b : k < 2 ^ h) :
    v (u, tree h k) = g (e (.parent (v (u, tree h (2 * k))) (v (u, tree h (2 * k + 1))))) := by
  rw [tree, dif_pos b]; exact (sol _).trans (if_pos a)
theorem key_eq : Hash.Table.key (M := Id) (g ∘ e) h (v (u, .seed)) = key v u := by
  have := node_heap (par := fun l r => g (e (.parent l r))) (val := fun k => v (u, tree h k)) (inner_eq sol u) (leaf_eq sol u) h 0 le_rfl (by simp)
  rw [Nat.sub_self] at this
  rw [key, ← show _ = v (u, tree h 1) from this, salt_eq sol]; rfl
end
theorem fits (corrupt) : (layout e h n corrupt strict).Fits where
  start g sol s := by
    refine (Hop.fixed_map ..).trans ?_
    rw [show fixed g (each n fun _ => (Hash.Table.scheme e h).keygen) = _ from fixed_keys g
      (f := fun x => (Hash.Table.key (M := Id) (g ∘ e) h x, x)) (fun x => by
        rw [fixed_bind, Hash.Table.sim_key (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl)
      (fun u : Fin n => (u, (.seed : Name h))) fun _ _ a => congrArg Prod.fst a, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => Prod.ext (funext fun u => ?_) (funext fun u => ?_))
    · show Hash.Table.key (M := Id) (g ∘ e) h (z (u, .seed)) = _
      rw [← seed_eq (s z)]; exact key_eq (s z) u
    · exact Prod.ext (seed_eq (s z) u).symm (seed_eq (s z) u).symm
  output g z v l y s := by
    refine (Hop.fixed_map ..).trans ?_
    rw [Hash.Table.sim_eval (Sim.fixed g) (fixed_oracle e g), PMF.pure_map]
    exact congrArg (fun x => PMF.pure (some (g (e (.output _ _ _ x _))))) (secret_eq s y.1 y.2.1)
  act g z v l a s := by
    cases a with
    | prove u x a =>
      refine (Hop.fixed_map ..).trans ?_
      rw [show fixed g ((Hash.Table.scheme e h).prove ..) = _ from Hop.fixed_map ..,
        Hash.Table.sim_prove (Sim.fixed g) (fixed_oracle e g), PMF.pure_map, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (congrArg (fun x => (some x, ())) (Prod.ext (secret_eq s u x.1) ?_)) (update_eq_self ..))
      exact siblings_heap (val := fun k => v (u, tree h k)) (inner_eq s u)
        (fun c hc => (congrArg (Hash.Table.leaf (M := Id) (g ∘ e) _ · c) (salt_key v u)).trans (leaf_eq s u c hc)) x.1.2
    | corrupt u => rfl
  pub v v' s := funext fun u => by simp only [layout, key, s _ (.pub (tree_pub ..)), s (u, .salt) (.pub (.inl rfl))]
  ans l a v v' s := by
    cases a with
    | prove u x a =>
      exact congrArg (fun x => (some x, ())) (Prod.ext (congrArg (fun y : Node => cut 16 y) (s (u, .secret x.1) (.shown (.inl ⟨x, .head _, rfl⟩))))
        (List.map_congr_left fun _ _ => s _ (.pub (tree_pub ..))))
    | corrupt u =>
      cases corrupt
      exacts [rfl, congrArg some (s _ (.shown (.inr ⟨.head _, rfl⟩)))]
  none := by simp [layout]
  grows l a i := Or.imp (fun ⟨x, b, c⟩ => ⟨x, .tail _ b, c⟩) fun b => ⟨.tail _ b.1, b.2⟩
  opens l y s := by
    refine ⟨l, List.suffix_refl l, ?_⟩
    cases s (y.1, .secret y.2.1) (.inr (.inr rfl)) with
    | pub a => simp [layout, family] at a
    | shown a =>
      rcases a with ⟨x, a, c⟩ | a
      exacts [.inr ⟨x, (), a, .inr (Name.secret.inj c)⟩, nomatch a.2]
    | hash _ a =>
      cases a (y.1, .seed) rfl with
      | pub a => simp [layout, family] at a
      | shown a =>
        rcases a with ⟨_, _, a⟩ | a
        · cases a
        · obtain ⟨p, q, rfl⟩ := List.append_of_mem a.1
          exact .inl ⟨q, List.suffix_append .., trivial⟩
      | hash a _ => exact a.elim
theorem merkle_of (H : Laws.DeltaHides) : Merkle := fun _ _ e h n corrupt hh hn =>
  secret_of H (layout e h n corrupt) (ok_of hh rare_strict ⟨by positivity, fun S w x => le_trans (pr_mono _ fun _ a =>
    ⟨a.1, by simpa only [salt_key, family, if_true] using a.1.2, a.2.2⟩) ((hidden hh hn).2 S w x)⟩) (fits corrupt)
theorem salted_of (H : Laws.DeltaHides) : Salted := fun _ _ e h n corrupt hh hn =>
  secretOn_of H (layout e h n corrupt false) (δ₀ := 1) Apart
    (ok_of hh rare_loose ⟨zero_le_one, fun _ _ _ => pr_le_of_mean zero_le_one (by simpa using mean_ind_le_one ..)⟩)
    (hidden hh hn) (fits corrupt)
end Vrf.Hash.Secrecy.Table
