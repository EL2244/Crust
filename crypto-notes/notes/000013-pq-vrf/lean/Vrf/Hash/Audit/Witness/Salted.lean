import Vrf.Hash.Audit.Proof.Salted
import Vrf.Hash.Audit.Witness.Bias
/-! # Bias under the hashed salt: pins, an honest run, and verifiers that lose -/
noncomputable section
namespace Vrf.Hash.Audit.Salted
open Classical Common Vrf.Core Vrf.Hash.Bias.Witness
open Quantum.Textbook (pr random)

/-- The game audits the shown heads under their hash and judges that key, key generation makes that key, and the claim has the
stated terms. -/
def Wired : Prop := (∀ (X Msg : Type) k (e : Pt k Node Msg ↪ X) V W n g ρ v (l : Claims k Msg n),
    let s := g (e (.heads v)); let pk := (ρ, s, root (M := Id) (fun a x => cut 16 (g (e (.narrow s a x)))) join k.h v)
    shows e V W (.fixed g) (pure (ρ, v, l)) = (Env.fixed g).Pr
      ((fun L => ∃ w, W pk w ∧ w ⊆ L) <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l)) ∧
  (∀ (X Msg : Type) k (e : Pt k Node Msg ↪ X), (hashed e).keygen = do
    let seed ← sample (unif Node); let ρ := cut k.own (← oracle e (.wide (.salt seed))) k.own_le
    let v ← each _ fun c => secret (oracle e) seed (c, k.first) >>= head (oracle e) ρ (c, k.first)
    let pk ← oracle e (.heads v) >>= audit (oracle e) ρ v; pure (pk, seed, v)) ∧
  (Unbiased ↔ ∀ (X Msg : Type) [Fintype Msg] k (e : Pt k Node Msg ↪ X) (n : ℕ) W (ε : ℝ) A (q : ℕ), 0 ≤ ε →
    (∀ pk, ¬ W pk [] ∧ pr (unif (k.Pos × Msg → Node)) (fun f => ∃ w, W pk w ∧ ∀ z ∈ w, f z.1 = z.2) ≤ ε) → Law.Calls All A q →
    let N : ℝ := q + 2 ^ (k.h + 2) + n * (k.L + k.h + 2) + 2 * k.h + 4
    shows e (scheme e fun v => oracle e (.heads v)).verify W (n := n) (rom X) A ≤ N * ε + N / 2 ^ 128 + (2 ^ k.h + 2) * N ^ 2 / 2 ^ 256)
/-- An honest owner shows the outputs at any n inputs. -/
def Honest : Prop := ∀ (X Msg : Type) k (e : Pt k Node Msg ↪ X) ρ seed n (x : Fin n → k.Pos × Msg),
  shows e (hashed e).verify (fun _ w => w.map (·.1) = .ofFn x) (rom X) (do
    let v ← each _ fun c => secret (oracle e) seed (c, k.first) >>= head (oracle e) ρ (c, k.first)
    let salt ← oracle e (.heads v)
    (ρ, v, ·) <$> each n fun i => do
      let s ← secret (oracle e) seed (x i).1; let p ← path (th (oracle e) salt) join k.h v (x i).1.1; pure (x i, s, p)) = 1
abbrev slot : Kind := .table 0 (by decide)
abbrev P := Pt slot Node Unit
/-- A verifier that leaves the key out of the output. -/
def keyless : Check P slot Node Unit := fun pk x π => do
  if ← opens call pk x.1 π then some <$> output call 0 x.1 π.1 x.2 else pure none
/-- A verifier that does not check the opening, on two messages. -/
abbrev P₂ := Pt slot Node (Fin 2)
def unchecked : Check P₂ slot Node (Fin 2) := fun pk x π => some <$> output call pk x.1 π.1 x.2
/-- Against the first the owner takes its own salt from the output. Against the second it grinds each message alone. -/
def Loses : Prop := ¬ Fair (.refl P) keyless ∧ ¬ Fair (.refl P₂) unchecked
/-- At 2^20 heads, ε = 2^-128 and N = 2^100 the bound is below 2^-26. -/
def Small : Prop := let N : ℝ := 2 ^ 100; N * (1 / 2 ^ 128) + N / 2 ^ 128 + (2 ^ 20 + 2) * N ^ 2 / 2 ^ 256 < 1 / 2 ^ 26

def played {X Msg : Type} {k n} (e : Pt k Node Msg ↪ X) (V : Check X k Node Msg) (W : k.Key Node → List ((k.Pos × Msg) × Node) → Prop)
    (A : Prog X (Nodes X) (Str k.own × k.Heads × Claims k Msg n)) : Prog X (Nodes X) Prop := do
  let a ← A; let pk ← oracle e (.heads a.2.1) >>= audit (oracle e) a.1 a.2.1
  Bias.Holds (W pk) <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) a.2.2
theorem shows_eq {X Msg : Type} {k n} (e : Pt k Node Msg ↪ X) (V W E A) : shows e V W (n := n) E A = E.Pr (played e V W A) := rfl
theorem fixed_shows {X Msg : Type} {k n} (e : Pt k Node Msg ↪ X) (g V W) {A : Prog X (Nodes X) _} {ρ v} {l : Claims k Msg n}
    (h : fixed g A = .pure (ρ, v, l)) : let pk := audit (M := Id) (fun p => g (e p)) ρ v (g (e (.heads v)))
    fixed g (played e V W A) = fixed g (Bias.Holds (W pk) <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l) := by
  have H := sim_oracle e g
  simp only [played, fixed_bind, h, PMF.pure_bind, show ∀ a, fixed g _ = _ from H, show ∀ a b c, fixed g _ = _ from sim_audit _ H]
theorem all_shown {X Msg : Type} {k n} {V : Check X k Node Msg} {g : X → Node} {pk} {l : Claims k Msg n}
    {y : Fin n → Node} {W : List _ → Prop}
    (h : ∀ i, fixed g (V pk (l i).1 (l i).2) = .pure (some (y i))) (w : W (.ofFn fun i => ((l i).1, y i))) :
    fixed g (Bias.Holds W <$> Bias.accepted ⟨_, _, Node, _, V⟩ (fun _ => some pk) l) = .pure True := by
  rw [Bias.accepted, fixed_map, fixed_map, Witness.each_fixed (v := fun i => some ((l i).1, y i)) fun i => by
    simp only [Option.elim, fixed_map, h, PMF.pure_map, Option.map_some], PMF.pure_map, PMF.pure_map]
  exact congrArg PMF.pure (eq_true ⟨_, w, fun z hz => by simpa using hz⟩)
theorem wired : Wired := ⟨fun _ _ _ e _ _ _ g _ _ _ => by
  simp only [shows_eq, Env.Pr, Env.law_fixed]
  exact congrArg (fun p : PMF Prop => (p True).toReal) (fixed_shows e g _ _ rfl), fun _ _ _ _ => rfl, .rfl⟩
theorem honest : Honest := fun X Msg k e ρ seed n x => Witness.rom_sure fun g => by
  have H := sim_oracle e g
  let G p := g (e p)
  let v : k.Heads := fun c => head (M := Id) G ρ (c, k.first) (secret (M := Id) G seed (c, k.first))
  let π i : k.Proof := (secret (M := Id) G seed (x i).1, path (M := Id) (th (M := Id) G (G (.heads v))) join k.h v (x i).1.1)
  refine (fixed_shows e g _ _ (ρ := ρ) (v := v) (l := fun i => (x i, π i)) ?_).trans ?_
  · rw [fixed_bind, Witness.each_fixed (v := v) fun c => by
        rw [fixed_bind, show fixed g _ = _ from sim_secret _ H seed (c, k.first), PMF.pure_bind]; exact sim_head _ H ..,
      PMF.pure_bind, fixed_bind, show fixed g _ = _ from H _, PMF.pure_bind, fixed_map,
      Witness.each_fixed (v := fun i => (x i, π i)) fun i => by
        simp only [fixed_bind, show ∀ a b, fixed g _ = _ from sim_secret _ H, PMF.pure_bind, fixed_pure,
          show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h]; rfl, PMF.pure_map]
  refine all_shown (y := fun i => output (M := Id) G _ (x i).1 (π i).1 (x i).2)
      (fun i => (fixed_verify e (fun v => oracle e (.heads v)) g ..).trans
    (congrArg _ (if_pos ((opens_iff ..).2 ⟨path_length .., ?_⟩)))) (by simp [List.map_ofFn, Function.comp_def])
  refine Eq.trans ?_ (implied_path _ join k.h _ (x i).1.1)
  congr 1
  exact head_secret ..
theorem keyless_loses : ¬ Fair (.refl P) keyless := fun f => by
  let W (pk : slot.Key Node) (w : List ((slot.Pos × Unit) × Node)) := ∃ y : Node, cut 16 y = pk.1 ∧ w = [(((0, 0), ()), y)]
  have := f 1 W (1 / 2 ^ 128) (do
      let y ← call (.wide (.output 0 (ix 0) (ix 1) 0 ())); let v ← call (.wide (.leaf (cut 16 y) (ix 0) 0))
      pure (cut 16 y, fun _ => v, fun _ => (((0, 0), ()), 0, []))) 2 (by positivity) (fun pk => ⟨nofun, ?_⟩)
    ⟨by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · rw [shows_eq, Witness.rom_sure fun g => (fixed_shows _ g keyless W rfl).trans
      (all_shown (y := fun _ => g (.wide (.output 0 (ix 0) (ix 1) 0 ()))) (fun _ => ?_) (Exists.intro _ ⟨rfl, rfl⟩))] at this
    · norm_num [Kind.h, Kind.L] at this
    · refine (fixed_bind ..).trans ((congrArg (PMF.bind · _) ((sim_opens (Sim.fixed g) (H := call) (H' := g) (fun _ => rfl) ..).trans
        (congrArg PMF.pure ((opens_iff ..).2 ⟨rfl, rfl⟩)))).trans (PMF.pure_bind ..))
  · refine le_trans (le_of_le_of_eq (Bias.pr_mono _ ?_) (pr_point ((0, 0), ()) fun y : Node => cut 16 y = pk.1)) ?_
    · rintro f ⟨_, ⟨y, a, rfl⟩, k⟩
      exact (congrArg (cut 16 ·) (k _ List.mem_cons_self)).trans a
    · exact (Bias.pr_le_iff (by positivity)).2 (cut_le _)
def tries (pk : slot.Key Node) (u : Fin 2 × Fin 1024) : P₂ := .wide (.output pk (ix 0) (ix 1) (secrets u.2) u.1)
theorem tries_inj (pk) : Function.Injective (tries pk) := fun i j h => by
  injection h with h; injection h with _ _ _ h h'; exact Prod.ext h' (secrets.injective h)
theorem often : 1 / 2 ≤ pr (unif (Fin 2 × Fin 1024 → Node)) fun ω => ∀ m, ∃ i, ω (m, i) 0 = 0 := by
  have a (m : Fin 2) : pr (unif (Fin 2 × Fin 1024 → Node)) (fun ω => ¬ ∃ i, ω (m, i) 0 = 0) ≤ 1 / 4 :=
    (pr_comp (s := fun i : Fin 1024 => (m, i)) (fun _ _ t => congrArg Prod.snd t)
      fun f : Fin 1024 → Node => ¬ ∃ i, f i 0 = 0).trans_le misses
  have := (Bias.pr_mono (unif (Fin 2 × Fin 1024 → Node)) (E := fun ω => ¬ ∀ m, ∃ i, ω (m, i) 0 = 0) fun ω t =>
    by_contra fun n => t (Fin.forall_fin_two.2 (not_or.1 n |>.imp not_not.1 not_not.1))).trans
        ((Bias.pr_or ..).trans (add_le_add (a 0) (a 1)))
  rw [pr_not] at this; linarith
def grinds (pk : slot.Key Node) : Prog P₂ (Nodes P₂) (Str slot.own × slot.Heads × Claims slot (Fin 2) 2) :=
  grind (fun i => tries pk (0, i)) >>= fun i => grind (fun i => tries pk (1, i)) >>= fun j =>
    pure (0, 0, fun m => (((0, 0), m), secrets (![i, j] m), []))
theorem fixed_grinds (g pk) :
    fixed g (grinds pk) = .pure (0, 0, fun m => (((0, 0), m), secrets (pick fun i => g (tries pk (m, i))), [])) := by
  rw [grinds, fixed_bind, fixed_grind, PMF.pure_bind, fixed_bind, fixed_grind, PMF.pure_bind]
  exact congrArg (fun l => PMF.pure (0, 0, l)) (funext fun m => by fin_cases m <;> rfl)
theorem calls_grinds (pk) : Law.Calls All (grinds pk) 2048 :=
  calls_seq (a := 1024) (b := 1024) (calls_grind ..).law fun _ => calls_seq (a := 1024) (b := 0) (calls_grind ..).law fun _ => trivial
theorem unchecked_loses : ¬ Fair (.refl P₂) unchecked := fun f => by
  let W (_ : slot.Key Node) (w : List ((slot.Pos × Fin 2) × Node)) :=
      ∃ y : Fin 2 → Node, (∀ m, y m 0 = 0) ∧ w = .ofFn fun m => (((0, 0), m), y m)
  have := f 2 W (1 / 256 ^ 2) ((call (.heads 0) >>= audit call 0 0) >>= grinds) 2050 (by positivity) (fun pk => ⟨nofun, ?_⟩)
    (calls_seq (a := 2) (b := 2048) ⟨by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ calls_grinds)
  · refine absurd (le_trans ?_ this) (show ¬ (1 / 2 : ℝ) ≤ _ by norm_num [Kind.h, Kind.L])
    rw [shows_eq, rom, Bias.env_pr]
    refine staged (pt := fun _ : Unit => .heads 0) (fun _ _ _ => rfl) fun ω F yes no =>
      staged (pt := fun _ : Unit => .narrow (ω ()) (addr 0 0 0) 0) (fun _ _ _ => rfl) fun ω' F' yes' no' => ?_
    let pk : slot.Key Node := (0, ω (), cut 16 (ω' ()))
    refine often.trans (random_ge (tries_inj pk) fun g t => ⟨True, ?_, trivial⟩)
    let g' x := (F x).getD ((F' x).getD (g x))
    have a : g' (.heads 0) = ω () := congrArg (Option.getD · _) (yes ())
    have b : g' (.narrow (ω ()) (addr 0 0 0) 0) = ω' () :=
      (congrArg (Option.getD · _) (no _ fun ⟨_, u⟩ => by cases u)).trans (congrArg (Option.getD · _) (yes' ()))
    have k : audit (M := Id) g' 0 0 (g' (.heads 0)) = pk := by rw [a]; exact congrArg (fun y => (0, ω (), cut 16 y)) b
    have o u : g' (tries pk u) = g (tries pk u) :=
      (congrArg (Option.getD · _) (no _ fun ⟨_, u⟩ => by cases u)).trans (congrArg (Option.getD · _) (no' _ fun ⟨_, u⟩ => by cases u))
    rw [fixed_reads, fixed_reads]
    have c : fixed g' (call (.heads 0) >>= audit call 0 0) = .pure pk := congrArg PMF.pure k
    refine (fixed_shows (.refl P₂) g' unchecked W (by rw [fixed_bind, c, PMF.pure_bind, fixed_grinds])).trans ?_
    erw [k]
    refine all_shown (y := fun m => g' (tries pk (m, pick fun i => g' (tries pk (m, i))))) (fun _ => rfl) ⟨_, fun m => ?_, rfl⟩
    exact pick_spec (v := fun i => g' (tries pk (m, i))) ((t m).imp fun i h => (congrFun (o _) 0).trans h)
  · refine le_trans (le_of_le_of_eq (Bias.pr_mono _ ?_) (pr_comp (s := fun m : Fin 2 => (((0, 0) : slot.Pos), m))
      (fun _ _ t => congrArg Prod.snd t) fun f : Fin 2 → Node => ∀ m, f m 0 = 0))
      (by rw [pr_all 2 fun y : Node => y 0 = 0, pr_zero]; norm_num)
    rintro f ⟨_, ⟨y, a, rfl⟩, k⟩ m
    exact (congrFun (k _ (List.mem_ofFn.2 ⟨m, rfl⟩)) 0).trans (a m)
theorem loses : Loses := ⟨keyless_loses, unchecked_loses⟩
theorem small : Small := by norm_num [Small]
end Vrf.Hash.Audit.Salted
