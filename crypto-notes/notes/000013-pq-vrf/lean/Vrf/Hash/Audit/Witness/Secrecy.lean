import Vrf.Hash.Audit.Proof.SecretFits
import Vrf.Hash.Audit.Proof.Bytes
import Vrf.Hash.Secrecy.Witness.Pins
/-! # Controls for the pseudorandomness of audited keys -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Quantum Vrf.Core Vrf.Hash.Secrecy.Witness
variable {X Salt : Type} {k : Kind} (e : Pt k Salt Bool ↪ X) (draw : k.Heads → Prog X (Nodes X) Salt)
abbrev plain := published e draw fun _ : Unit => id
/-- With one tag the scheme is the audited scheme, with the heads beside its key. -/
def Itself : Prop := (fun y => (y.1.1, y.2)) <$> (plain e draw).keygen = (scheme e draw).keygen ∧ ∀ pk s x,
  (plain e draw).eval pk s ((), x) = (scheme e draw).eval pk.1 s x ∧ (plain e draw).prove pk s ((), x) = (scheme e draw).prove pk.1 s x ∧
  (plain e draw).verify pk ((), x) = (scheme e draw).verify pk.1 x
/-- The output hashes f of the head in place of the secret. -/
@[reducible] def bare (f : Node → Str k.size) : Scheme X (Nodes X) :=
  { plain e draw with eval := fun pk s x => some <$> output (oracle e) pk.1 x.2.1 (f (s.2 x.2.1.1)) x.2.2 }
/-- An output with no secret is predicted by one call, since the heads are public. A proof opens the other messages of its
position. Two tags that name one key share their outputs. -/
def Exposed : Prop := (∀ f, Loses ((bare e draw f).system ((bare e draw f).lasting 1)) 1) ∧
  Loses ((plain e draw).system ((plain e draw).lasting 1)) 1 ∧ Loses (crowd e draw (fun _ : Bool => id) 1 false) 0
/-- The system in which only the acts that pass `keep` open entries. -/
@[reducible] def counting (S : System X (Nodes X)) (keep : S.Act → Bool) : System X (Nodes X) :=
  { S with opens := fun l => S.opens (l.filter (keep ·.1)) }
/-- Among n owners an entry is open just if its owner was corrupted, or proved the position or a later one of its chain. Both acts
give the outputs away, so the system loses if either is not counted as opening. -/
def Crowded : Prop := ∀ (T : Type) (pick : T → Salt × Half → Salt × Half) n,
  (∀ c l (y : Fin n × T × k.Pos × Bool), System.Opened (S := crowd e draw pick n c) l y ↔ (.corrupt y.1, true) ∈ l ∨
    ∃ t j m, y.2.2.1.2 ≤ j ∧ (.prove y.1 (t, (y.2.2.1.1, j), m) (), true) ∈ l) ∧
  (Nonempty T → 0 < n → Loses (counting (crowd e draw pick n true) (· matches .prove ..)) 2 ∧
    Loses (counting (crowd e draw pick n false) fun _ => false) 1)
/-- The proof under another salt and root t follows from the proof under the key and the heads. -/
def Resalted : Prop := ∀ g pk t s x, fixed g ((scheme e draw).prove (pk.1, t) s x ()) = fixed g do
  let r ← (scheme e draw).prove pk s x (); let p ← path (th (oracle e) t.1) join k.h s.2 x.1.1
  pure ((r.1.1.map (·.1, p), ()), r.2)
/-- The premises hold, at the byte map, for one tag and for the tags that name any salt and root. -/
def Hidden : Prop := (∀ k s, ∃ e : Pt k (Str s) Bytes ↪ Bytes, ∀ p, e p = p.bytes) ∧
  (∀ k : Kind, ∀ n ≤ 2 ^ 65, k.Hides n (1 / 2 ^ 128)) ∧ ∀ r : Salt × Half,
  Function.Injective ((fun (_ : Unit) => id) · r) ∧ Function.Injective ((fun (t : Salt × Half) (_ : Salt × Half) => t) · r)

theorem itself : Itself e draw := ⟨(Functor.map_map ..).trans (id_map' _), fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
theorem exposed : Exposed e draw := by
  let p : k.Pos := (0, k.first)
  refine ⟨fun f => loses_of card_node
      (fun pk => .ask (.inl (e (.wide (.output (pk 0).1 (ix p.1) (ix (p.2 + 1)) (f ((pk 0).2 0)) true)))) fun y =>
          .ret [((0, (), p, true), y)])
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g => from_start fun y hy => ?_,
    loses_of card_node (fun pk => .ask (.inr (.act (.prove 0 ((), p, true) ()))) fun π =>
      .ask (.inl (e (.wide (.output (pk 0).1 (ix p.1) (ix (p.2 + 1)) (π.1.elim 0 (·.1)) false)))) fun y => .ret [((0, (), p, false), y)])
      (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => from_start fun y hy => ?_,
    loses_of card_node (fun _ => .ask (.inr (.output (0, true, p, true))) fun y => .ret [((0, false, p, true), y.getD 0)])
      (fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩) fun g => from_start fun y hy => ?_⟩
  · simp only [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    have := mem_fixed_each hv 0
    simp only [fixed_map, PMF.mem_support_map_iff] at this
    obtain ⟨z, -, hz⟩ := this
    refine win ⟨⟨by simp [System.Opened, System.acts], by simp⟩, ?_⟩
    simp only [← hz]; rfl
  all_goals
    simp only [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨v, -, rfl⟩ := hy
    have H := sim_oracle e g
    have b {α β} (p : Prog X (fun _ => Node) α) (f : α → Prog X _ β) : fixed g (p.bind f) = _ := fixed_bind g p f
    have c (x) : fixed g (call x) = .pure (g x) := rfl
    have r {α} (a : α) : fixed g (.ret a) = .pure a := rfl
    simp only [Prog.serve, System.host, System.predicts, anyOf, output, List.take, List.foldr, b, c, r, fixed_bind, fixed_map, fixed_pure,
      show ∀ a b, fixed g _ = _ from sim_secret _ H, show ∀ x, fixed g (oracle e x) = _ from H, PMF.pure_map, PMF.pure_bind,
      show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h]
    exact win ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩
theorem last_secret (k : Kind) : ∃ p : k.Pos, ∀ (H : Pt k Salt Bool → Node) seed,
    secret (M := Id) H seed p = cut k.size (H (.wide (.secret seed (ix p.1)))) (Secret.size_le k) := by
  cases k with
  | table => exact ⟨(0, 0), fun _ _ => rfl⟩
  | chains s _ =>
    have := s.hL.1
    refine ⟨(0, ⟨s.L - 1, Nat.sub_lt this one_pos⟩), fun H seed => ?_⟩
    simp only [secret, show s.L - (s.L - 1 + 1) = 0 by omega]; rfl
theorem crowded : Crowded e draw := fun T pick n => by
  refine ⟨fun c l ⟨u, t, ⟨a, b⟩, m⟩ => (opened_users _ _ (fun _ => rfl) ..).trans (or_congr_right
    ⟨by rintro ⟨⟨t', ⟨_, j⟩, m'⟩, _, x, y | ⟨rfl, y⟩⟩; exacts [by cases y; exact ⟨_, _, _, le_rfl, x⟩, ⟨t', j, m', y, x⟩],
      fun ⟨_, _, _, y, x⟩ => ⟨_, _, x, .inr ⟨rfl, y⟩⟩⟩), fun ⟨t⟩ hn => ?_⟩
  obtain ⟨p, hp⟩ := last_secret (Salt := Salt) k
  let i : Fin n := ⟨0, hn⟩
  let out (pk : k.Key Salt × k.Heads) x := e (.wide (.output (pk.1.1, pick t pk.1.2) (ix p.1) (ix (p.2 + 1)) x true))
  refine ⟨loses_of card_node (fun pk => .ask (.inr (.act (.corrupt i))) fun z =>
      .ask (.inl (e (.wide (.secret (z.elim 0 (·.1)) (ix p.1))))) fun x =>
      .ask (.inl (out (pk i) (cut k.size x (Secret.size_le k)))) fun y => .ret [((i, t, p, true), y)])
      (fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩) fun g => from_start fun y hy => ?_,
    loses_of card_node (fun pk => .ask (.inr (.act (.prove i (t, p, true) ()))) fun π =>
      .ask (.inl (out (pk i) (π.1.elim 0 (·.1)))) fun y => .ret [((i, t, p, true), y)])
      (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => from_start fun y hy => ?_⟩
  all_goals
    simp only [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨v, -, rfl⟩ := hy
    have H := sim_oracle e g
    have b {α β} (p : Prog X (fun _ => Node) α) (f : α → Prog X _ β) : fixed g (p.bind f) = _ := fixed_bind g p f
    have c (x) : fixed g (call x) = .pure (g x) := rfl
    have r {α} (a : α) : fixed g (.ret a) = .pure a := rfl
    simp only [Prog.serve, System.host, System.predicts, anyOf, output, List.take, List.foldr, b, c, r, fixed_bind, fixed_map, fixed_pure,
      show ∀ a b, fixed g _ = _ from sim_secret _ H, show ∀ x, fixed g (oracle e x) = _ from H, PMF.pure_map, PMF.pure_bind,
      show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h, hp, Function.update_self]
    exact win ⟨⟨by simp [System.Opened, System.acts, List.suffix_cons_iff], by simp⟩, rfl⟩
theorem resalted : Resalted e draw := fun g pk t s x => by
  have H := sim_oracle e g
  simp only [fixed_bind, fixed_pure, show ∀ a b, fixed g _ = _ from sim_secret _ H, PMF.pure_bind, Option.map_some,
    show ∀ s a b, fixed g _ = _ from fun s => sim_path _ (sim_th _ H s) join k.h]
theorem hidden : Hidden (Salt := Salt) := by
  refine ⟨fun k s => ⟨⟨_, fun x y => (separated k s x y).1⟩, fun _ => rfl⟩, fun k n hn => ?_, fun r => ⟨fun _ _ _ => rfl, fun _ _ h => h⟩⟩
  cases k with
  | table => exact ⟨hn.trans (by norm_num), rfl⟩
  | chains s hh =>
    have a : (n : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hn
    have b : (2 : ℝ) ^ s.h ≤ 2 ^ 31 := by gcongr; norm_num
    have c : (s.L : ℝ) ≤ 2 ^ 32 := by exact_mod_cast s.hL.2.le
    exact (show (n : ℝ) * 2 ^ s.h * s.L / 2 ^ 256 ≤ 2 ^ 65 * 2 ^ 31 * 2 ^ 32 / 2 ^ 256 by gcongr).trans (by norm_num)
/-- The controls, for each kind, salt and draw. -/
def SecretControls : Prop := ∀ (X Salt : Type) k (e : Pt k Salt Bool ↪ X) draw,
  Itself e draw ∧ Exposed e draw ∧ Crowded e draw ∧ Resalted e draw ∧ Hidden (Salt := Salt)
theorem secretControls : SecretControls := fun _ _ _ e draw => ⟨itself e draw, exposed e draw, crowded e draw, resalted e draw, hidden⟩
end Vrf.Hash.Audit.Witness
