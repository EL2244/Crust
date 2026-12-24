import Planted.Base
import Validator.ValidatorProofs.FormlessBlocks
import Validator.ValidatorProofs.SetUpTest
import Acceptance.WalletRows.Payer
/-! Priced can hold while V accepts: with no press, and blocks without forms, the finder sees the public and named strings only. -/
open Classical
namespace ByteValidator.PlantedCases
open Formless
/-- Every report on bs is empty. -/
def Bare (V : Validator) (c : Cfg) (fl : V.Files) (bs : List Str) : Prop := ∀ r g, ∀ R ∈ V.run c fl r g bs, R = ⟨[], [], []⟩
/-- The program asks what it likes, presses no key, and e holds at the end. -/
def Quiet {U : ℕ} {α : Type} (e : α → Prop) : Pg U α → Prop
  | .out o => e o
  | .ask _ k => ∀ a, Quiet e (k a)
  | .press .. => False
/-- All three parts are quiet, and e holds of net, files, blocks and names. -/
def Still {W : Warden} {U : ℕ} (X : World W U) (e : Out W.1 → Prop) : Prop :=
  Quiet (fun z => ∀ Y, Quiet (fun y => ∀ r, Quiet (fun o => e ⟨y.1, y.2.1, o.1, o.2⟩) (y.2.2 r)) (z.2 Y)) X.Z
/-- A tree without marks, whose results meet e. -/
def Blank {α : Type} (e : α → Prop) : Q α → Prop
  | .done a => e a
  | .ask _ n k => n = none ∧ ∀ a, Blank e (k a)
theorem Blank.go {α : Type} {e : α → Prop} : ∀ (l) {t : Q α} {g}, Blank e t → Blank e (t.go l g)
  | [], .done _, _, h | [], .ask .., _, h | _ :: _, .done _, _, h => h
  | _ :: l, .ask .., _, h => go l (h.2 _)
theorem Quiet.play {U : ℕ} {α β : Type} {e : β → Prop} {D} {f : α → Q β} : ∀ {B : Pg U α}, Quiet (fun a => Blank e (f a)) B → Blank e (B.play D f)
  | .out _, h => h
  | .ask .., h => ⟨rfl, fun a => play (h a)⟩
theorem Quiet.mono {U : ℕ} {α : Type} {e e' : α → Prop} (h : ∀ a, e a → e' a) : ∀ {B : Pg U α}, Quiet e B → Quiet e' B
  | .out a, x => h a x
  | .ask .., x => fun a => mono h (x a)
section
variable {V : Validator} {U T N : ℕ} {P : Play V U} (h : Blank (fun o => Bare V o.c o.files o.bs ∧ ∀ ch ∈ parse o.c o.bs, ¬ Pair nmf (o.N.Pub o.c ch)) P.t)
  (ω : Tape T) (τ : Fin N → Tape T)
include h
theorem blank_none (b) : ¬ P.Short ω ∧ ¬ P.Wide ω τ b := by
  have d : ∀ {o R}, P.Ends ω o R → R = ⟨[], [], []⟩ ∧ ∀ ch ∈ parse o.c o.bs, ¬ Pair nmf (o.N.Pub o.c ch) := fun x =>
    have := x.1 ▸ h.go (.ofFn ω) (g := fun _ => none); ⟨this.1 _ _ _ x.2, this.2⟩
  have m : ∀ n, ¬ P.Marks ω n := fun n ⟨j, _, e⟩ => by
    have := h.go ((List.ofFn ω).take j) (g := fun _ => none)
    rw [Play.next] at e
    split at e
    · rename_i u; rw [u] at this; exact nomatch this.1.symm.trans e
    · cases e
  have k : ∀ s, P.Known ω s → ∃ o R, P.Ends ω o R ∧ ∃ ch ∈ parse o.c o.bs, o.N.Pub o.c ch s := fun s ⟨o, R, x, y⟩ => ⟨o, R, x, by
    rcases y with y | ⟨n, i, -⟩ | y
    · exact y
    · exact (m n i).elim
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨z, i, -⟩ := y a i
      rw [(d x).1] at i; cases i⟩
  have s : ¬ P.Short ω := fun ⟨s, t, x, y, n, q⟩ => by
    obtain ⟨o, R, e, ch, i, x⟩ := k s x
    obtain ⟨_, _, e', _, j, y⟩ := k t y
    cases e.1.symm.trans e'.1
    exact (d e).2 ch i ⟨s, t, x, Option.mem_unique j i ▸ y, n, q⟩
  have g : ∀ b o, ¬ P.Good ω b o := fun b o ⟨⟨_, R, x, i⟩, _⟩ => by rw [(d x).1] at i; cases b <;> cases i
  have w : ∀ s, (∃ ω', P.Seen ω τ b ω' ∧ P.Known ω' s) ∨ Spelled 0 (P.Row ω τ) s → P.Known ω s := by
    rintro s (⟨_, rfl | ⟨a, -, j, k, l, -⟩, x⟩ | x)
    · exact x
    · rw [show P.reads ω τ a j = 0 from Nat.sInf_eq_zero.mpr (.inl (.inl fun _ ⟨_, _, o, x, _⟩ => (g a o x).elim))] at l; cases l
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨_, _, o, _, _, _, _, _, _, x, _⟩ := x a i
      exact (g _ o x).elim
  exact ⟨s, fun ⟨x, y, a, b, n, q⟩ => s ⟨x, y, w x a, w y b, n, nmf_cut q⟩⟩
end
section
variable {W : Warden} {U : ℕ} {X : World W U} (h : Still X fun o => Bare W.1 o.c o.files o.bs ∧ ∀ ch ∈ parse o.c o.bs, ¬ Pair nmf (o.N.Pub o.c ch)) (n : ℕ) (b : Bool)
include h
theorem still_zero : X.short n = 0 ∧ X.wide n b = 0 :=
  have k := fun r k σ => show Blank _ (pl X n r k σ).t from
    ⟨rfl, fun _ => Quiet.play (h.mono fun _ h => Quiet.play ((h _).mono fun _ h => Quiet.play (h r)))⟩
  ⟨pr_zero X n fun r _ σ ω => (blank_none (N := 0) (k r _ σ) ω nofun b).1, avg_eq X n fun r _ σ ω τ => if_neg (blank_none (k r _ σ) ω τ b).2⟩
/-- For a still world whose reports are bare and whose public strings hold no pair, Priced holds in every mode, for every T, once N is at least 2^140. -/
theorem still_priced (l : 2 ^ 140 ≤ X.N) : X.Priced n b := by
  have : 0 ≤ X.reruns n b := (avg_const X n 0).ge.trans (avg_le X n fun _ _ _ _ _ => by positivity)
  rw [World.Priced, (still_zero h n b).1, (still_zero h n b).2]
  exact ⟨l, div_nonneg (Nat.cast_nonneg _) (by norm_num), div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one this)) (by norm_num)⟩
end
theorem step_log {c net g s b s' k} (h : LS.step c net g s b = some (s', k)) (e : k.ys = []) : rlog k.cols = none := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, -, h⟩ := B.1 h; obtain ⟨⟨⟨ms, fs⟩, r0⟩, hu, h⟩ := B.1 h; obtain ⟨v, hv, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨zs, hz, h⟩ := B.1 h
  iterate 3 obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨w, hw, h⟩ := B.1 h; obtain ⟨_, ht, h⟩ := B.1 h
  iterate 3 obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨_, -, ⟨⟩⟩ := B.1 h
  cases e; cases mines_nil hz; cases hv; cases hw
  exact no_log hu (test_ok.1 ht)
theorem run_bare {X : Type} {M : Mods X} {c nf g} : ∀ {bs : List Str} {v v' : VS}, bs.foldlM (VS.step M c nf g) v = .ok v' →
    ∃ ks, LS.run c nf.net g v.s bs = some (v'.s, ks) ∧ (ks.flatMap (·.ys) = [] → v'.R = v.R)
  | [], _, _, h => pure_ok.1 h ▸ ⟨_, rfl, fun _ => rfl⟩
  | b :: bs, v, _, h => by
    simp only [List.foldlM_cons, VS.step, bind_ok, orE_ok, pure_ok, test_ok] at h
    obtain ⟨_, ⟨q, e, -, -, m, -, r, p, -, -, rfl⟩, t⟩ := h
    obtain ⟨ks, t, k⟩ := run_bare t
    refine ⟨q.2 :: ks, by rw [LS.run, e]; exact congrArg (Option.map _) t, fun x => ?_⟩
    obtain ⟨x, y⟩ := List.append_eq_nil_iff.1 (List.flatMap_cons ▸ x)
    simp only [proofs, bind_ok, orE_ok, pure_ok, x, step_log e x] at p
    obtain ⟨_, ⟨⟩, _, ⟨⟩, -, -, _, ⟨⟩, _, ⟨⟩, rfl⟩ := p
    exact k y
theorem mkV_bare {X : Type} (M : Mods X) {c nf bs} (h : ∀ ch ∈ parse c bs, ch.forms = []) : Bare (mkV M) c nf bs := fun r g R e => by
  obtain ⟨v', e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e0
  unfold VS.init at e1
  split at e1 <;> [skip; cases e1]
  obtain ⟨s0, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨ks, t, k⟩ := run_bare (M := M) (c := c) (nf := nf) (g := g) (bs := bs) (v := ⟨s0, .init, ⟨[], [], []⟩, []⟩) (v' := v') (by
    revert e2; cases bs.foldlM (VS.step M c nf g) _ <;> rintro ⟨⟩; rfl)
  obtain ⟨_, p, -, u⟩ := (ledgerV_ok c nf.net g bs _ ks (by rw [ledgerV, e3]; exact t)).1
  exact k (List.map_eq_nil_iff.1 (u.forms.symm.trans (h _ p)))
/-- On a chain without forms the validator reports no seal, no octet and no approval. -/
theorem theZ_bare {c fl bs} (h : ∀ ch ∈ parse c bs, ch.forms = []) : Bare theZ.1 c fl bs := fun r g R e => by
  obtain ⟨_, R0, -, y, rfl⟩ := run_in (f := Raws.of fl) e
  rw [mkV_bare theM h r g R0 y]; rfl
theorem theZ_empty (c fl) : Bare theZ.1 c fl [] := theZ_bare fun _ h => by cases h; rfl
/-- Priced holds for theZ with no press, on small chains without forms whose listed strings have different digests, once N is 2^140. -/
theorem theZ_priced {U} {X : World theZ U} (h : Still X fun o => ∀ ch ∈ parse o.c o.bs, ch.forms = [] ∧ Small o.c ch ∧ Clean (npubs o.c ch o.N))
    (l : 2 ^ 140 ≤ X.N) (n b) : X.Priced n b :=
  still_priced (h.mono fun _ h Y => (h Y).mono fun _ h r => (h r).mono fun _ h =>
    ⟨theZ_bare fun ch m => (h ch m).1, fun ch m => no_pair (h ch m).2.1 (h ch m).2.2⟩) n b l
/-- On the empty chain with no names the list does not depend on the net, which may be made from G's answers. -/
theorem empty_priced (c : Clean (npubs c0 ⟨0, [], [], [], []⟩ ⟨[], [], [], []⟩)) {U} {X : World theZ U}
    (h : Still X fun o => o.bs = [] ∧ o.N = ⟨[], [], [], []⟩) (l : 2 ^ 140 ≤ X.N) (n b) : X.Priced n b :=
  theZ_priced (h.mono fun _ h Y => (h Y).mono fun _ h r => (h r).mono fun _ h ch m => by
    rw [h.1] at m; cases m; rw [h.2]; exact ⟨rfl, ⟨nofun, Nat.zero_le _, Nat.zero_le _⟩, by simpa only [npubs, pubs, Chain.flc, Chain.key, Chain.file, List.filter_nil, List.flatMap_nil] using c⟩) l n b
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.theZ_priced
#print axioms ByteValidator.PlantedCases.empty_priced
