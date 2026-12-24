import Vrf.Hash.Lms.Proof.AnyKey
import Vrf.Hash.Secrecy.Proof.Base
import Vrf.Hash.OneInput.Proof.Real
import Vrf.Core.Main
/-! The values of LMS keys form a family. -/
noncomputable section
namespace Vrf.Hash.Lms
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {Sg Msg X N : Type} {s : Shape} {e : Point s.p Sg Msg ↪ X} {n : ℕ}

theorem node_at {par : ℕ → N → N → N} {leaf val : ℕ → N} {h : ℕ} (hp : ∀ k, k ≠ 0 → k < 2 ^ h → val k = par k (val (2 * k)) (val (2 * k + 1)))
    (hl : ∀ c < 2 ^ h, leaf c = val (2 ^ h + c)) (l i : ℕ) (a : l ≤ h) (b : i < 2 ^ (h - l)) :
    nodeI (fun l i => par (2 ^ (h - l - 1) + i)) leaf l i = val (2 ^ (h - l) + i) := by
  induction l generalizing i with
  | zero => exact hl i b
  | succ l ih =>
    have e : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by rw [← pow_succ', show h - (l + 1) + 1 = h - l by omega]
    have : 2 ^ (h - l) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [nodeI_succ, ih _ (by omega) (by omega), ih _ (by omega) (by omega), hp (_ + i) (by omega) (by omega), e, Nat.sub_sub]
    congr 2 <;> ring
theorem tree_leaf (c : Fin (2 ^ s.h)) : (tree s (2 ^ s.h + c) : Name s Sg) = .leaf c := by
  rw [tree, dif_neg (by omega)]; congr 1; exact Fin.ext (by simp)
theorem tree_pub (u k) : (u, tree s k) ∈ (family s e n).pub := by
  unfold tree; split_ifs; exacts [.inr (.inr ⟨_, rfl⟩), .inr (.inl ⟨_, rfl⟩)]
theorem rank_tree (u : Fin n) {k : Fin (2 ^ s.h)} {k' : ℕ} (a : k < k') :
    (family s e n).rank (u, tree s k') < (family s e n).rank (u, .inner k) := by
  have := k.2
  unfold tree; split_ifs <;> simp only [family] <;> omega
theorem salt_key (v : Fin n × Name s Sg → Node) (u) : (keyOf v u).salt = ident v u := Table.salt_append ..
theorem wide : 2 * 2 ^ s.h ≤ 2 ^ 32 := by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by have := s.hh; omega)
theorem ix_fin {c c' : Fin (2 ^ s.h)} (a : ix c = ix c') : c = c' := by
  have := wide (s := s); exact Fin.ext (ix_inj (by omega) (by omega) a)
theorem ix_leaf {c c' : Fin (2 ^ s.h)} (a : ix (2 ^ s.h + c) = ix (2 ^ s.h + c')) : c = c' := by
  have := wide (s := s); have := ix_inj (by omega) (by omega) a; exact Fin.ext (by omega)
theorem at_chain {i i' : Fin s.p} (a : Fin.ofNat 32768 i = Fin.ofNat 32768 i') : i = i' := by
  have := s.hp; have : i.1 % 32768 = i'.1 % 32768 := congrArg Fin.val a; exact Fin.ext (by omega)
theorem at_step {j j' : Fin (s.top + 1)} (a : Fin.ofNat 256 (j + 255) = Fin.ofNat 256 (j' + 255)) : j = j' := by
  have := s.ht; have : (j.1 + 255) % 256 = (j'.1 + 255) % 256 := congrArg Fin.val a; exact Fin.ext (by omega)
theorem salt_of {v v' : Fin n × Name s Sg → Node} {u u'} (a : keyOf v u = keyOf v' u') : ident v u = ident v' u' :=
  (salt_key v u).symm.trans ((congrArg Table.Key.salt a).trans (salt_key v' u'))
variable [Fintype Sg]
/-- A point names its owner, and so the one value that it must hold. -/
theorem hidden : (family s e n).Hidden (fun _ => True) (1 / 2 ^ 256) := by
  refine ⟨by positivity, fun S w x => ?_⟩
  let U := @PMF.uniformOfFintype (Fin n × Name s Sg → Node) (@Pi.instFintype _ _ (fun a b => propDecidable (a = b)) _ _) _
  have tp (u k) : (family s e n).Known S (u, tree s k) := .pub (tree_pub u k)
  have sp (u) : (family s e n).Known S (u, .id) := .pub (.inl rfl)
  have guess (b : Fin n × Name s Sg) (y : Node) {E : (Fin n × Name s Sg → Node) → Prop}
      (h : ∀ u, E u → ¬ (family s e n).Known S b ∧ mix ((family s e n).Known S) w u b = y) : pr U E ≤ 1 / 2 ^ 256 :=
    (Bias.pr_mono _ fun u a => ⟨(), h u a⟩).trans
      ((pr_guess_of spread_node ((family s e n).Known S) w (fun _ : Unit => b) y).trans (by simp))
  have none {E : (Fin n × Name s Sg → Node) → Prop} (h : ∀ u, ¬ E u) : pr U E ≤ 1 / 2 ^ 256 := (pr_none _ h).trans_le (by positivity)
  by_cases c : ∃ u, let v := mix ((family s e n).Known S) w u
      (family s e n).good v ∧ True ∧ ∃ a, (family s e n).Live a ∧ ¬ (family s e n).Open S a ∧ (family s e n).point a v = x
  swap; · exact none (not_exists.1 c)
  obtain ⟨u₀, g₀, -, a₀, l₀, no₀, rfl⟩ := c
  have same {u t t'} (a : ident (mix ((family s e n).Known S) w u) t = ident (mix ((family s e n).Known S) w u₀) t') : t = t' :=
    g₀ (Eq.trans (by simp only [ident, mix, if_pos (sp t)]) a)
  generalize mix ((family s e n).Known S) w u₀ = v₀ at same
  rcases a₀ with ⟨t₀, _ | _ | ⟨q, i, j⟩ | q | q | k | _⟩ | ⟨t₀, q, m⟩
  · exact l₀.elim
  · exact l₀.elim
  · refine guess (t₀, before q i j) (v₀ (t₀, before q i j)) fun u ⟨_, _, a, l, no, p⟩ => ?_
    rcases a with ⟨t, _ | _ | _ | _ | _ | _ | _⟩ | ⟨t, _, _⟩ <;>
      first | exact l.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    obtain ⟨o, a, b, c, d⟩ := Point.step.inj (e.injective p)
    obtain rfl := same o; obtain rfl := ix_fin a; obtain rfl := at_chain b; obtain rfl := at_step c
    exact ⟨fun k => no (by rintro _ (rfl | rfl); exacts [sp _, k]), d⟩
  · obtain ⟨i, h⟩ : ∃ i, ¬ (family s e n).Known S (t₀, .link q i (.last _)) := by_contra fun k => no₀ (by
      rintro _ (rfl | ⟨i, rfl⟩); exacts [sp _, not_not.1 (not_exists.1 k i)])
    refine guess (t₀, .link q i (.last _)) (v₀ (t₀, .link q i (.last _))) fun u ⟨_, _, a, l, no, p⟩ => ?_
    rcases a with ⟨t, _ | _ | _ | _ | _ | _ | _⟩ | ⟨t, _, _⟩ <;>
      first | exact l.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    obtain ⟨o, a, b⟩ := Point.pub.inj (e.injective p)
    obtain rfl := same o; obtain rfl := ix_fin a
    exact ⟨h, congrFun b _⟩
  · refine guess (t₀, .once q) (v₀ (t₀, .once q)) fun u ⟨_, _, a, l, no, p⟩ => ?_
    rcases a with ⟨t, _ | _ | _ | _ | _ | _ | _⟩ | ⟨t, _, _⟩ <;>
      first | exact l.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    obtain ⟨o, a, b⟩ := Point.leaf.inj (e.injective p)
    obtain rfl := same o; obtain rfl := ix_leaf a
    exact ⟨fun k => no (by rintro _ (rfl | rfl); exacts [sp _, k]), b⟩
  · exact absurd (by rintro _ (rfl | rfl | rfl); exacts [sp _, tp .., tp ..]) no₀
  · exact absurd (by rintro _ rfl; exact sp _) no₀
  · refine guess (t₀, .once q) (v₀ (t₀, .once q)) fun u ⟨_, _, a, l, no, p⟩ => ?_
    rcases a with ⟨t, _ | _ | _ | _ | _ | _ | _⟩ | ⟨t, _, _⟩ <;>
      first | exact l.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    obtain ⟨o, a, b, -⟩ := Point.output.inj (e.injective p)
    obtain rfl := same (salt_of o); obtain rfl := ix_fin a
    exact ⟨fun k => no (by rintro _ (rfl | rfl | rfl); exacts [sp _, tp .., k]), b⟩
theorem family_ok : (family s e n).Ok (n ^ 2 / 2 ^ 129) (1 / 2 ^ 256) where
  nonneg := by positivity
  reads a v v' x := by
    rcases a with ⟨u, _ | _ | _ | _ | _ | _ | _⟩ | ⟨u, c, m⟩ <;> simp_all [family, keyOf, ident]
  below i l j hj := by
    rcases i with ⟨u, _ | _ | ⟨_, _, j⟩ | _ | _ | k | _⟩
    · exact l.elim
    · exact l.elim
    · rcases hj with rfl | rfl
      · simp [family]
      · cases j using Fin.cases <;> simp [family, before]
    · have := s.ht
      rcases hj with rfl | ⟨_, rfl⟩ <;> simp [family]; omega
    · rcases hj with rfl | rfl <;> simp [family]
    · have : k.1 ≠ 0 := l
      rcases hj with rfl | rfl | rfl
      exacts [by simp [family], rank_tree u (by omega), rank_tree u (by omega)]
    · obtain rfl := hj; exact Nat.one_pos
  apart v a b g la lb p := by
    rcases a with ⟨u, _ | _ | _ | _ | _ | _ | _⟩ | ⟨u, _, _⟩ <;> rcases b with ⟨u', _ | _ | _ | _ | _ | _ | _⟩ | ⟨u', _, _⟩ <;>
      first | exact la.elim | exact lb.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    all_goals replace p := e.injective p
    · obtain ⟨a, b, c, d, -⟩ := Point.step.inj p; rw [g a, ix_fin b, at_chain c, at_step d]
    · obtain ⟨a, b, -⟩ := Point.pub.inj p; rw [g a, ix_fin b]
    · obtain ⟨a, b, -⟩ := Point.leaf.inj p; rw [g a, ix_leaf b]
    · obtain ⟨a, b, -⟩ := Point.inner.inj p; rw [g a, ix_fin b]
    · obtain ⟨a, b, c, d⟩ := Point.digest.inj p; rw [g a, ix_fin b, c, d]
    · obtain ⟨a, b, -, d⟩ := Point.output.inj p; rw [g (salt_of a), ix_fin b, d]
  rare := (pr_birthday spread_half (fun u : Fin n => (u, Name.id)) fun _ _ a => congrArg Prod.fst a).trans (le_of_eq (by
    rw [Fintype.card_fin, mul_one_div, div_div, ← pow_succ']))
  hidden S w x := le_trans (Bias.pr_mono _ fun _ a => ⟨a.1, trivial, a.2⟩) (hidden.2 S w x)
section
variable {g : X → Node} {z v : Fin n × Name s Sg → Node} (sol : (family s e n).Solves g z v) (u : Fin n)
include sol
theorem seed_eq : v (u, .seed) = z (u, .seed) := (sol _).trans (if_neg id)
theorem id_eq : v (u, .id) = z (u, .id) := (sol _).trans (if_neg id)
theorem secret_eq : secretOf v u = keep s (z (u, .seed)) fun x => z (u, .link x.1 x.2 0) := by
  unfold secretOf keep; split
  · rw [seed_eq sol]
  · exact congrArg _ (funext fun x => (sol _).trans (if_neg (by simp [family, *])))
theorem start_eq (q : Fin (2 ^ s.h)) (i : Fin s.p) : start s (M := Id) (g ∘ e) (secretOf v u) (ident v u) q i = v (u, .link q i 0) := by
  unfold secretOf keep; split
  · exact ((sol (u, .link q i 0)).trans (if_pos (.inl ‹_›))).symm
  · show v (u, .link (.ofNat _ q) i 0) = _
    rw [Fin.ofNat_val_eq_self]
theorem link_eq (q : Fin (2 ^ s.h)) (i : Fin s.p) (j : Fin (s.top + 1)) :
    runI s (g ∘ e) (ident v u) q i 0 j (start s (M := Id) (g ∘ e) (secretOf v u) (ident v u) q i) = v (u, .link q i j) := by
  induction j using Fin.induction with
  | zero => rw [Fin.val_zero, run_self]; exact start_eq sol u q i
  | succ j ih =>
    rw [Fin.val_succ, run_succ _ _ _ _ _ _ (Nat.zero_le _), show (j : ℕ) = j.castSucc from rfl, ih,
      show Fin.ofNat 256 j.castSucc = .ofNat _ (j.succ + 255) from Fin.ext (by simp [Fin.val_ofNat]; omega)]
    exact ((sol (u, .link q i j.succ)).trans (if_pos (.inr (Fin.succ_ne_zero _)))).symm
theorem values_at (q : Fin (2 ^ s.h)) (d) : values s (M := Id) (g ∘ e) (secretOf v u) (ident v u) q d = fun i => v (u, .link q i (d i)) :=
  (values_eq ..).trans (funext fun i => link_eq sol u q i _)
theorem once_eq (q : Fin (2 ^ s.h)) : once s (M := Id) (g ∘ e) (secretOf v u) (ident v u) q = v (u, .once q) :=
  (congrArg (fun y => g (e (.pub _ _ y))) (values_at sol u q _)).trans ((sol (u, .once q)).trans (if_pos trivial)).symm
theorem leaf_eq (c) (hc : c < 2 ^ s.h) : leaf s (M := Id) (g ∘ e) (secretOf v u) (ident v u) c = v (u, tree s (2 ^ s.h + c)) := by
  rw [tree_leaf ⟨c, hc⟩]
  exact (congrArg (fun y => g (e (.leaf _ _ y))) (once_eq sol u ⟨c, hc⟩)).trans ((sol (u, .leaf ⟨c, hc⟩)).trans (if_pos trivial)).symm
theorem node_eq (l i : ℕ) (a : l ≤ s.h) (b : i < 2 ^ (s.h - l)) :
    nodeI (par s (M := Id) (g ∘ e) (ident v u)) (leaf s (M := Id) (g ∘ e) (secretOf v u) (ident v u)) l i = v (u, tree s (2 ^ (s.h - l) + i)) :=
  node_at (par := fun k l r => g (e (.inner (ident v u) (ix k) l r))) (val := fun k => v (u, tree s k))
    (fun k a b => by rw [tree, dif_pos b]; exact (sol _).trans (if_pos a)) (leaf_eq sol u) l i a b
theorem key_eq : key s (M := Id) (g ∘ e) (secretOf v u) (ident v u) = keyOf v u :=
  congrArg (Fin.append (ident v u)) ((node_eq sol u s.h 0 le_rfl (by simp)).trans (by simp))
end
omit [Fintype Sg] in
theorem fixed_keygen (g : X → Node) : fixed g (scheme s e).keygen = (unif (Node × Node × Starts s)).map fun z =>
    (key s (M := Id) (g ∘ e) (keep s z.2.1 z.2.2) (cut 16 z.1), keep s z.2.1 z.2.2) :=
  congrArg (unif (Node × Node × Starts s)).bind (funext fun z => (fixed_bind g (key s (oracle e) _ (cut 16 z.1)) _).trans (by
    rw [show fixed g _ = _ from sim_key s (Sim.fixed g) (H := oracle e) (H' := g ∘ e) (fun _ => rfl) _ _, PMF.pure_bind]; rfl))
theorem fits (corrupt) : (layout s e n corrupt).Fits where
  start g sol S := by
    refine (OneInput.fixed_map ..).trans ((congrArg (PMF.map _) (OneInput.fixed_each (n := n) g _ _ _ fun _ => fixed_keygen g)).trans ?_)
    rw [← unif_pi, PMF.map_comp]
    let J := Bool ⊕ Fin (2 ^ s.h) × Fin s.p
    have a := unif_comp (Y := Node) (fun x : Fin n × J => ((x.1, x.2.elim (cond · .seed .id) fun c => .link c.1 c.2 0) : Fin n × Name s Sg)) (by
      rintro ⟨_, (_ | _) | ⟨_, _⟩⟩ ⟨_, (_ | _) | ⟨_, _⟩⟩ h <;> simp_all)
    have b : (unif (Fin n × J → Node)).map (fun y u => (y (u, .inl false), y (u, .inl true), fun c => y (u, .inr c))) =
        unif (Fin n → Node × Node × Starts s) := by
      let E : (Fin n × J → Node) ≃ (Fin n → Node × Node × Starts s) := ⟨fun y u => (y (u, .inl false), y (u, .inl true), fun c => y (u, .inr c)),
        fun w x => x.2.elim (cond · (w x.1).2.1 (w x.1).1) (w x.1).2.2, fun y => funext (by rintro ⟨_, (_ | _) | _⟩ <;> rfl), fun _ => rfl⟩
      refine ext_mean fun φ => (mean_map ..).trans ?_
      convert mean_unif_congr E φ <;> rfl
    rw [← b, ← show _ = unif (Fin n × J → Node) from by convert a, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => Prod.ext (funext fun u => ?_) (funext fun u => ?_))
    · show key s (M := Id) (g ∘ e) (keep s (z (u, .seed)) fun x => z (u, .link x.1 x.2 0)) (cut 16 (z (u, .id))) = _
      rw [← secret_eq (S z), ← id_eq (S z)]; exact key_eq (S z) u
    · exact Prod.ext (secret_eq (S z) u).symm (secret_eq (S z) u).symm
  output g z v l y S := OneInput.fixed_map_pure _ ((sim_eval s (Sim.fixed g) (H := oracle e) (H' := g ∘ e) (fun _ => rfl) ..).trans
    (congrArg (fun K => PMF.pure (g (e (.output _ _ K _)))) ((congrArg (once s (M := Id) _ _ · _) (salt_key ..)).trans (once_eq S y.1 y.2.1))))
  act g z v l a S := by
    cases a with
    | prove u x a =>
      refine (OneInput.fixed_map_pure _ (OneInput.fixed_map_pure _
        (sim_sign s (Sim.fixed g) (H := oracle e) (H' := g ∘ e) (fun _ => rfl) ..))).trans
        (congrArg PMF.pure (Prod.ext (congrArg (fun x => (some x, ())) ?_) (update_eq_self ..)))
      show (a.1, a.2, values s (M := Id) _ (secretOf v u) (keyOf v u).salt _ (s.digits (g (e (.digest (keyOf v u).salt _ _ _)))),
        siblingsI (par s (M := Id) _ (keyOf v u).salt) (leaf s (M := Id) _ (secretOf v u) (keyOf v u).salt) s.h x.1) = _
      rw [salt_key, values_at S, siblingsI_eq, ← show v (u, .digest x.1 a.2 a.1) = g (e (.digest (ident v u) (ix x.1) a.2 a.1)) from (S _).trans (if_pos trivial)]
      refine congrArg (fun p => (a.1, a.2, _, p)) (List.map_congr_left fun l hl => node_eq S u _ _ (List.mem_range.1 hl).le (Nat.xor_lt_two_pow ?_ ?_))
      · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (List.mem_range.1 hl).le]; exact x.1.2
      · exact Nat.one_lt_two_pow (by have := List.mem_range.1 hl; omega)
    | corrupt u => rfl
  pub v v' S := funext fun u => by simp only [layout, keyOf, ident, S _ (.pub (tree_pub ..)), S (u, .id) (.pub (.inl rfl))]
  ans l a v v' S := by
    cases a with
    | prove u x a =>
      have d := S (u, .digest x.1 a.2 a.1) (.hash trivial (by rintro _ rfl; exact .pub (.inl rfl)))
      have k (i j) : (layout s e n corrupt).F.Known ((layout s e n corrupt).shown ((.prove u x a, true) :: l)) (u, .link x.1 i j) := by
        induction j using Fin.induction with
        | zero => exact .shown (.inl ⟨x, a, i, .head _, rfl⟩)
        | succ j ih => exact .hash (.inr (Fin.succ_ne_zero _)) (by rintro _ (rfl | rfl); exacts [.pub (.inl rfl), ih])
      simp only [layout, d, fun i j => S _ (k i j), fun k => S _ (.pub (tree_pub u k))]
    | corrupt u =>
      cases corrupt
      exacts [rfl, congrArg some (congrArg₂ (keep s) (S _ (.shown (.inr ⟨.head _, .inl rfl⟩)))
        (funext fun _ => S _ (.shown (.inr ⟨.head _, .inr ⟨_, _, rfl⟩⟩))))]
  none := by simp [layout]
  grows l a i := Or.imp (fun ⟨x, b, c, d, f⟩ => ⟨x, b, c, .tail _ d, f⟩) fun b => ⟨.tail _ b.1, b.2⟩
  opens l y S := by
    refine ⟨l, List.suffix_refl l, ?_⟩
    have theft (a : (UserAct.corrupt y.1, true) ∈ l) : (system s e n corrupt).opens l y := by
      obtain ⟨p, q, rfl⟩ := List.append_of_mem a
      exact .inl ⟨q, List.suffix_append .., trivial⟩
    have link (i j) (k : (layout s e n corrupt).F.Known ((layout s e n corrupt).shown l) (y.1, .link y.2.1 i j)) : (system s e n corrupt).opens l y := by
      induction j using Fin.induction with
      | succ j ih =>
        cases k with
        | pub a => simp [layout, family] at a
        | shown a => rcases a with ⟨_, _, _, _, a⟩ | a; exacts [absurd (Name.link.inj a).2.2 (Fin.succ_ne_zero _), theft a.1]
        | hash _ a => exact ih (a _ (.inr rfl))
      | zero =>
        cases k with
        | pub a => simp [layout, family] at a
        | shown a => rcases a with ⟨x, a, _, b, c⟩ | a; exacts [.inr ⟨x, a, b, .inr (Name.link.inj c).1⟩, theft a.1]
        | hash _ a =>
          cases a (y.1, .seed) (.inr rfl) with
          | pub a => simp [layout, family] at a
          | shown a => rcases a with ⟨_, _, _, _, a⟩ | a; exacts [(nomatch a), theft a.1]
          | hash a _ => exact a.elim
    cases S (y.1, .once y.2.1) (.inr (.inr rfl)) with
    | pub a => simp [layout, family] at a
    | shown a => rcases a with ⟨_, _, _, _, a⟩ | a; exacts [(nomatch a), theft a.1]
    | hash _ a => exact link ⟨0, s.hp.1⟩ _ (a _ (.inr ⟨_, rfl⟩))
theorem secret : Secret := fun _ _ _ _ s e n corrupt => secret_of Core.deltaHides (layout s e n corrupt) family_ok (fits corrupt)
end Vrf.Hash.Lms
