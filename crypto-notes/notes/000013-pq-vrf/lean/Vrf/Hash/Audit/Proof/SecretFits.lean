import Vrf.Hash.Audit.Proof.SecretFamily
import Vrf.Hash.Audit.Proof.Registrar
/-! The layout describes the code of the audited scheme. -/
noncomputable section
namespace Vrf.Hash.Audit.Secret
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {X Salt Msg T : Type} {k : Kind} {e : Pt k Salt Msg ↪ X} {pick : T → Salt × Half → Salt × Half} {σ : Node → Salt}
  {hashed : Bool} {n : ℕ}
/-- The values of one owner under the hash G. -/
structure Values (G : Pt k Salt Msg → Node) (σ : Node → Salt) (w : Name k → Node) : Prop where
  own : w .own = G (.wide (.salt (w .seed)))
  link : ∀ c j, w (.link c j) = G (point σ w (.link c j))
  narrow : ∀ a, a.1 ≠ 0 → w (.narrow a) = G (point σ w (.narrow a))
theorem values {g : X → Node} {z v} (s : (family e pick σ hashed n).Solves g z v) (u) :
    Values (fun p => g (e p)) σ fun b => v (u, b) :=
  ⟨(s (u, .own)).trans (if_pos trivial), fun c j => (s (u, .link c j)).trans (if_pos trivial), fun a h => (s (u, .narrow a)).trans (if_pos h)⟩
section
variable {G : Pt k Salt Msg → Node} {w : Name k → Node} (s : Values G σ w)
include s
theorem secret_eq (p : k.Pos) : secret (M := Id) G (w .seed) p = shown w p := by
  cases k with
  | table => obtain ⟨c, j⟩ := p; obtain rfl : j = 0 := Subsingleton.elim ..
             exact congrArg (cut 16 ·) ((s.link c (Fin.last _)).trans (congrArg G (point_top ..))).symm
  | chains t =>
    have (j : Fin (t.L + 1)) : w (.link p.1 j) = (fun y => G (.wide (.step y)))^[t.L - j] (G (.wide (.secret (w .seed) (ix p.1)))) := by
      induction j using Fin.reverseInduction with
      | last => simpa using (s.link p.1 (Fin.last _)).trans (congrArg G (point_top ..))
      | cast j ih =>
        rw [s.link, point_step, ih, show t.L - j.castSucc = t.L - j.succ + 1 by have := j.2; simp; omega, iterate_succ_apply']; rfl
    exact (walkI_const ..).trans (this p.2.succ).symm
theorem heads_eq : each (M := Id) _ (fun c => secret (M := Id) G (w .seed) (c, k.first) >>= head (M := Id) G (own w) (c, k.first)) =
    heads w := by
  rw [each_pure']; funext c
  show head (M := Id) G _ _ (secret (M := Id) G (w .seed) (c, k.first)) = _
  rw [secret_eq s]
  have := (s.link c k.first.castSucc).trans (congrArg G (point_step ..))
  cases k <;> exact this.symm
theorem val_eq' (l i : ℕ) (a : l ≤ k.h) (b : i < 2 ^ (k.h - l)) :
    val (nar G (σ (w .audit))) join k.h (heads w) l i = cut 16 (w (at' k (2 ^ (k.h - l) + i))) := by
  induction l generalizing i with
  | zero =>
    rw [at_val (by simp at b ⊢; omega), s.narrow _ (by simp), val_eq]
    exact congrArg (fun x => cut 16 (G (.narrow (σ (w .audit)) (addr k.h 0 i) x))) (by simp [inp])
  | succ l ih =>
    have e : 2 ^ (k.h - l) = 2 * 2 ^ (k.h - (l + 1)) := by rw [← pow_succ', show k.h - (l + 1) + 1 = k.h - l by omega]
    have : 2 ^ (k.h - l) ≤ 2 ^ k.h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [at_val (by omega), s.narrow _ (by simp), val_eq]
    refine congrArg (fun x => cut 16 (G (.narrow (σ (w .audit)) (addr k.h (l + 1) i) x))) ?_
    rw [if_pos (by simp only; omega), inp, ih _ (by omega) (by omega), ih _ (by omega) (by omega), children, e, mul_add, add_assoc]
theorem audit_eq : audit (M := Id) G (own w) (heads w) (σ (w .audit)) = key σ w :=
  congrArg (fun r => (own w, σ (w .audit), r)) ((val_eq' s k.h 0 le_rfl (by simp)).trans (by simp))
theorem path_eq (p : k.Pos) : path (M := Id) (th (M := Id) G (σ (w .audit))) join k.h (heads w) p.1 = (proof w p).2 := by
  refine (siblingsI_eq ..).trans (List.map_congr_left fun l hl => val_eq' s _ _ (List.mem_range.1 hl).le (Nat.xor_lt_two_pow ?_ ?_))
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (List.mem_range.1 hl).le]; exact p.1.2
  · exact Nat.one_lt_two_pow (by have := List.mem_range.1 hl; omega)
end
/-- n runs that each draw two values. -/
theorem fixed_twice {ι β : Type} [Fintype ι] {V : X → Type} (g : (x : X) → V x) {P : Prog X V β} {f : Node → Node → β}
    (h : fixed g P = (unif Node).bind fun x => (unif Node).map (f x)) (a b : Fin n → ι) (ab : Injective (Sum.elim a b)) :
    fixed g (each n fun _ => P) = (unif (ι → Node)).map fun z u => f (z (a u)) (z (b u)) := by
  have e₁ : fixed g (each n fun _ => P) = fixed g (each n fun _ => sample (unif (Node × Node)) >>= fun y => pure (f y.1 y.2)) := by
    have : fixed g P = fixed g (sample (unif (Node × Node)) >>= fun y => pure (f y.1 y.2)) := by
      rw [h, fixed_bind, fixed_sample]
      exact ext_mean fun φ => by simp only [Common.mean_bind, Common.mean_map, mean_unif_prod, fixed_pure, mean_pure]
    clear ab a b
    induction n with
    | zero => rfl
    | succ n ih => simp only [each, fixed_bind, ih] at this ⊢; rw [this]
  have : (unif (ι → Node)).map (· ∘ Sum.elim a b) = unif (Fin n ⊕ Fin n → Node) := by convert unif_comp (Y := Node) _ ab
  rw [e₁, fixed_each g (f := fun y => f y.1 y.2) (fun _ => rfl)]
  refine ext_mean fun φ => ?_
  let E := (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Node).trans (Equiv.arrowProdEquivProdArrow _ (fun _ => Node) fun _ => Node).symm
  rw [Common.mean_map, ← mean_unif_congr E, ← this, Common.mean_map, Common.mean_map]; rfl
theorem known_link {S u c j} (h : (family e pick σ hashed n).Known S (u, .link c j)) :
    j = 0 ∨ (∃ j', j ≤ j' ∧ (u, .link c j') ∈ S) ∨ (u, .seed) ∈ S := by
  have p (j) (a : (u, Name.link c j) ∈ (family e pick σ hashed n).pub) : j = 0 := by
    rcases a with a | a | ⟨_, a⟩ | ⟨_, a⟩ <;> cases a; rfl
  induction j using Fin.reverseInduction with
  | last =>
    rcases h with a | a | ⟨-, a⟩
    exacts [.inl (p _ a), .inr (.inl ⟨_, le_rfl, a⟩), by
      rcases a (u, .seed) ⟨_, by rw [ins_top]; rfl, rfl⟩ with (a | a | ⟨_, a⟩ | ⟨_, a⟩) | a | ⟨a, -⟩ <;>
        first | exact .inr (.inr a) | cases a]
  | cast j ih =>
    rcases h with a | a | ⟨-, a⟩
    exacts [.inl (p _ a), .inr (.inl ⟨_, le_rfl, a⟩), by
      rcases ih (a _ ⟨_, by rw [ins_step]; exact .inr rfl, rfl⟩) with a | ⟨j', l, a⟩ | a
      exacts [absurd a (Fin.succ_ne_zero j), .inr (.inl ⟨j', j.castSucc_le_succ.trans l, a⟩), .inr (.inr a)]]
variable {draw : k.Heads → Prog X (Nodes X) Salt}
theorem fits (hd : ∀ g v, fixed g (draw v) = (unif Node).map fun y => σ (if hashed then g (e (.heads v)) else y)) (corrupt) :
    (layout e draw pick σ hashed n corrupt).Fits where
  start g sol s := by
    have H := sim_oracle e g
    let G p := g (e p)
    let ρ x := cut k.own (G (.wide (.salt x))) k.own_le
    let hs x := each (M := Id) _ fun c => secret (M := Id) G x (c, k.first) >>= head (M := Id) G (ρ x) (c, k.first)
    have hv (seed ρ) : fixed g _ = _ := sim_each (Sim.fixed g) fun c : Fin (2 ^ k.h) =>
      (Sim.fixed g).bind (sim_secret _ H seed (c, k.first)) (sim_head _ H ρ (c, k.first))
    refine (Hop.fixed_map ..).trans ?_
    rw [show fixed g (each n fun _ => (published e draw pick).keygen) = _ from fixed_twice g
      (f := fun x y => ((audit (M := Id) G (ρ x) (hs x) (σ (if hashed then G (.heads (hs x)) else y)), hs x), x, hs x)) (by
        simp only [fixed_map, fixed_bind, fixed_sample, show ∀ x, fixed g (oracle e x) = _ from H, hv, PMF.pure_bind, fixed_pure, hd,
          show ∀ a b c, fixed g _ = _ from sim_audit _ H, PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.pure_map, comp_def]
        rfl)
      (fun u : Fin n => (u, (.seed : Name k))) (fun u => (u, .audit)) (by rintro (a | a) (b | b) h <;> cases h <;> rfl), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => ?_)
    have a (u) : z (u, .seed) = sol z (u, .seed) := ((s z (u, .seed)).trans (if_neg id)).symm
    have b (u) : ρ (sol z (u, .seed)) = own fun b => sol z (u, b) := congrArg (cut k.own · k.own_le) (values (s z) u).own.symm
    have c (u) : hs (sol z (u, .seed)) = heads fun b => sol z (u, b) := by simp only [hs, b]; exact heads_eq (values (s z) u)
    have d (u) : (if hashed then G (.heads (heads fun b => sol z (u, b))) else z (u, .audit)) = sol z (u, .audit) :=
      by cases hashed; exacts [((s z (u, .audit)).trans (if_neg nofun)).symm, ((s z (u, .audit)).trans (if_pos rfl)).symm]
    simp only [comp, a, b, c, d]
    exact Prod.ext (funext fun u => Prod.ext (audit_eq (values (s z) u)) rfl) rfl
  output g z v l y s := by
    have H := sim_oracle e g
    simp only [layout, fixed_bind, show ∀ a b, fixed g _ = _ from sim_secret _ H, PMF.pure_bind, fixed_map,
      secret_eq (values s y.1)]
    exact PMF.pure_map ..
  act g z v l a s := by
    have H := sim_oracle e g
    cases a with
    | prove u x a =>
      simp only [layout, fixed_map, fixed_bind, show ∀ a b, fixed g _ = _ from sim_secret _ H, PMF.pure_bind, fixed_pure, PMF.pure_map,
        show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h, secret_eq (values s u)]
      exact congrArg PMF.pure (Prod.ext (congrArg (fun x => (some (_, x), ())) (path_eq (values s u) x.2.1)) (update_eq_self ..))
    | corrupt u => rfl
  pub v v' s := funext fun u => by
    refine Prod.ext ?_ (funext fun c => s _ ((known u).2.2.1 c))
    simp only [layout, key, own, s _ (known u).1, s _ (known u).2.1, s _ ((known u).2.2.2 _)]
  ans l a v v' s := by
    cases a with
    | prove u x a =>
      simp only [layout, proof, shown, s _ ((known u).2.2.2 _), s (u, .link x.2.1.1 x.2.1.2.succ) (.shown (.inl ⟨x, .head _, rfl⟩))]
    | corrupt u =>
      cases corrupt
      · rfl
      · exact congrArg some (Prod.ext (s (u, .seed) (.shown (.inr ⟨.head _, rfl⟩))) (funext fun c => s _ ((known u).2.2.1 c)))
  none := by simp [layout]
  grows l a i := Or.imp (fun ⟨x, b, c⟩ => ⟨x, .tail _ b, c⟩) fun b => ⟨.tail _ b.1, b.2⟩
  opens l y s := by
    refine ⟨l, List.suffix_refl l, ?_⟩
    rcases known_link (s _ ⟨_, .inr (.inr (.inr rfl)), rfl⟩) with a | ⟨j, b, ⟨x, a, c⟩ | a⟩ | ⟨_, _, a⟩ | a
    · exact absurd a (Fin.succ_ne_zero _)
    · obtain ⟨d, rfl⟩ := Name.link.inj c
      exact .inr ⟨x, (), a, .inr ⟨d, Fin.succ_le_succ_iff.1 b⟩⟩
    · cases a.2
    · cases a
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem a.1
      exact .inl ⟨q, List.suffix_append .., trivial⟩
theorem secrecy : Audit.Secrecy := fun k n δ H X Msg T corrupt => by
  refine ⟨fun e pick i => secret_of Core.Proof.deltaHides _ (ok i H) (fits (fun g v => ?_) corrupt),
    fun e pick i => secret_of Core.Proof.deltaHides _ (ok i H) (fits (fun g v => ?_) corrupt)⟩
  · rw [fixed_sample, ← map_cut 16 16]; rfl
  · exact (PMF.map_const ..).symm
theorem page : SecrecyPage := fun n hn => by
  have a : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := secrecy (.table 20 (by decide)) n _ ⟨hn.trans (by norm_num), rfl⟩
  have c := secrecy (.chains ⟨10, 1024, by decide, by decide⟩ (by decide)) n (1 / 2 ^ 128) (by simp only [Kind.Hides]; push_cast; linarith)
  have t' : (Kind.table 20 (by decide)).meets n ≤ n ^ 2 / 2 ^ 128 := by
    simp only [Kind.meets, Kind.own, Kind.h, Kind.L]; rw [pow_succ 2 256, mul_pow]; norm_num; nlinarith
  have c' : (Kind.chains ⟨10, 1024, by decide, by decide⟩ (by decide)).meets n ≤ 1 / 2 ^ 135 := by
    simp only [Kind.meets, Kind.own, Kind.h, Kind.L]; rw [pow_succ 2 256, mul_pow]; norm_num; nlinarith
  exact ⟨fun X M T b => ⟨fun e p i => figures_of ((t X M T b).1 e p i).on t', fun e p i => figures_of ((t X M T b).2 e p i).on t'⟩,
    fun X M T b => ⟨fun e p i => figures_of ((c X M T b).1 e p i).on c', fun e p i => figures_of ((c X M T b).2 e p i).on c'⟩⟩
end Vrf.Hash.Audit.Secret
