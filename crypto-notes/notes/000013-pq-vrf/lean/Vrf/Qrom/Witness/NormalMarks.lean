import Vrf.Qrom.Witness.NormalSuper
import Vrf.Qrom.Statement.Trees
import Vrf.Qrom.Statement.Digest
import Vrf.Qrom.Statement.Joined
/-! # Pins of the marks, simulators of proofs, and names with a digest -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind bind_assoc
open scoped ENNReal
/-- What each mark counts, on an oracle below (x), a hash of the proof system (z), an inner or outer hash (p), and a request. -/
def Marks : Prop := ∀ (Q Z P En A K : Type) (x : Q) (z : Z) (p : P) (e : En) (a : A) (k : K),
  [.inl (.inl x), .inl (.inr p), .inr e].map onHash = [false, true, false] ∧
  [.inl (.inl x), .inl (.inr p), .inr e].map reading = [false, true, true] ∧
  [.inl x, .inr (.output e), .inr (.act a), .inr (.peek k)].map open' = [true, true, false, true] ∧
  [.inl (.inl (.inl x)), .inl (.inl (.inr z)), .inl (.inr p), .inr e].map Trees.hashes = [false, true, true, false]
section
variable (X V : Type) [Fintype X] [Fintype V] [Nonempty V] (c : Bool)
variable {X}
/-- A simulator of proofs for the small scheme. For a proof at x it reads the value at f x. -/
def prover (f : X → X) : Prover (users X V 1 c) :=
  { τ := Unit, Z := Empty, V := Nothing, ν := fun _ => pure (), start := fun _ => pure (), oracle := fun x => x.elim,
    agrees := fun a _ => pure (agreed X V 1 c a, ()), keeps := fun a _ => answer_done X V 1 c _ a,
    act := fun a _ _ => (·, ()) <$> answer X V 1 c (fun e => (·.getD (Classical.arbitrary V)) <$> right (call (R := fun _ => Option V) (e.1, f e.2))) a }
/-- It compares the proof at x with the value at x'. -/
def matching (x x' : X) : (users X V 1 c).Player Prop := fun _ => do
  let r ← req (T := users X V 1 c) (.act (.prove 0 x ())); (r.1 = ·) <$> req (T := users X V 1 c) (.output (0, x'))
variable (X) (D : Type)
/-- Two users beside an oracle with a digest for each. -/
abbrev digested := besides (users X V 2 c) fun _ : Fin 2 => D
def digest (_ : (digested X V c D).Pub) : Prog _ (Hash Nothing (Fin 2) D) (Fin 2 → D) := each 2 fun i => right (call (R := fun _ => D) i)
/-- The name drops the key. -/
abbrev nameless := (pinned X).hashedBy Bool fun _ x => pure x
/-- It fixes two keys, and proves both outputs. -/
def both : (nameless X).Owner 2 Unit := fun _ => (fun _ _ => some ()) <$> right (call (R := fun _ => Fin 2 → X) (![true, false], ()))
end
/-- The simulator of proofs answers truly from the value that a proof opens, and cannot read another value. -/
def Proves : Prop := Sized fun X V _ _ _ c => ∀ x x', let S := users X V 1 c
  S.real .closed (matching V c x x) = 1 ∧ (quiet S).real .closed ((prover V c (id : X → X)).layer.run (matching V c x x)) = 1 ∧
  (x ≠ x' → (quiet S).real .closed ((prover V c fun _ : X => x').layer.run (matching V c x x')) = 1 / Fintype.card V) ∧
  ∀ (f : X → X) y t, Law.Plain all ((prover V c f).oracle y t) 0
/-- Names with a digest from an oracle meet the premise, and two of them are equal with chance 1/|D|. -/
def Digested : Prop := Sized fun X V _ _ _ c => ∀ [Nonempty X] (D : Type) [Fintype D] [Nonempty D],
  Names (digest X V c D) (fun k => named (X := X) k.2) (fun _ e => (·, e.2) <$> right (call (R := fun _ => D) e.1)) ∧
  clashes (S := published _ (digest X V c D)) (fun k => named (X := X) k.2) (world .closed _ (unif D)) = 1 / Fintype.card D
/-- The term for equal names is needed in (f): two keys with one name show equal outputs at a late input with no call, where independent
draws are equal with chance 1/2. One accepted output hits a target with its chance, as in (g). -/
def Shared : Prop := ∀ (X : Type) (d : PMF X) (x : X), let χ := d.map fun x (_ : Fin 2) => x; let E := world .closed _ (unif Bool)
  let want (_ : (nameless X).Fixed 2 Unit) (y : Fin 2 → Option Bool) := y 0 ≠ none ∧ y 0 = y 1
  Counted Sum.isLeft onHash 0 0 0 0 (both X ()) ∧ (nameless X).steers E χ want (both X) = 1 ∧
  (nameless X).allowed E χ want (both X) (unif Bool) = 1 / 2 ∧ sameName (S := pinned X) (fun _ x => pure x) (unif Bool) χ .closed (both X) = 1 ∧
  (nameless X).hits E (fun _ _ => {true}) (fun _ => pure (true, x, ())) = 1 / 2
def MarksClaim : Prop := Marks ∧ Proves ∧ Digested ∧ Shared

theorem marks : Marks := fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
theorem proves : Proves := fun X V _ _ _ c x x' => by
  have run (f : X → X) (x' k) : (prover V c f).layer.run (matching V c x x') k = aside (fun _ : Empty => pure ())
      ((if System.Opened (S := users X V 1 c) [(.prove 0 x (), true)] (0, f x) then left (req (T := quiet (users X V 1 c)) (.output (0, f x))) else pure none) >>=
        fun v => (some (v.getD (Classical.arbitrary V)) = ·) <$> left (req (T := quiet (users X V 1 c)) (.output (0, x')))) := by
    refine congrArg (aside _) ?_
    by_cases h : System.Opened (S := users X V 1 c) [(.prove 0 x (), true)] (0, f x)
    · rw [if_pos h]
      exact congrArg (fun p => Prog.bind (Prog.bind (Prog.bind (Prog.bind p _) _) _) _) (if_pos h)
    · rw [if_neg h]
      exact congrArg (fun p => Prog.bind (Prog.bind (Prog.bind (Prog.bind p _) _) _) _) (if_neg h)
  refine ⟨one_of _ fun k => rfl, ?_, fun ne => ?_, fun _ y => y.elim⟩
  · rw [funext (run id x), if_pos ⟨_, List.suffix_rfl, .inr ⟨x, (), List.mem_cons_self, .inl rfl⟩⟩]
    refine (real_go ..).trans ((congrArg _ (mean_all fun y => ?_)).trans ENNReal.toReal_one)
    exact (go_ask _ rfl).trans ((go_ask _ rfl).trans ((go_end rfl).trans (ind_pos rfl)))
  · have shut : ¬ System.Opened (S := users X V 1 c) [(.prove 0 x (), true)] (0, x') := by
      rintro ⟨l, hl, ⟨l', h, -⟩ | ⟨y, a, h, e⟩⟩
      · simpa using (h.trans hl).mem List.mem_cons_self
      · have := hl.mem h; simp_all
    rw [funext (run (fun _ => x') x'), if_neg shut]
    refine (real_go ..).trans ((congrArg _ (.trans (congrArg _ (funext fun y => ?_))
      (mean_keys (0, x') fun u => ind (u = Classical.arbitrary V)))).trans (real_one _))
    exact (go_ask _ rfl).trans ((go_end rfl).trans (ind_congr (Option.some_inj.trans eq_comm)))
theorem digested_holds : Digested := fun X V _ _ _ c ⟨x⟩ D _ _ => by
  refine ⟨⟨fun _ _ _ => trivial, fun g k e => ?_⟩, (pr_lz _).trans ((congrArg _ (lz_draw.trans (mean_all fun _ => lz_draw.trans (mean_all fun _ =>
    (lz_new rfl).trans (mean_all fun a => (lz_new (by simp)).trans ((congrArg _ (funext fun b => lz_end.trans (ind_congr ?_))).trans
      ((mean_ind_eq _ a).trans ((mean_ind_eq (unif D) (Classical.arbitrary D)).trans (by simp)).symm))))))).trans (real_one (Classical.arbitrary D)))⟩
  · rcases e with ⟨i, x⟩; fin_cases i <;> rfl
  · refine ⟨fun h => by_contra fun ne => h fun e e' u => ?_, fun e h => ?_⟩
    · obtain ⟨i, y⟩ := e; obtain ⟨j, z⟩ := e'
      obtain ⟨u, rfl⟩ := Prod.mk.inj u
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne u).elim | exact (ne u.symm).elim
    · exact absurd (congrArg Prod.fst (@h (0, x) (1, x) (Prod.ext e.symm rfl))) Fin.zero_ne_one
theorem shared : Shared := fun X d x => by
  have inj (x : X) : Injective fun i : Fin 2 => ((![true, false] : Fin 2 → Bool) i, x) := fun i j e =>
    (by decide : ∀ i j : Fin 2, (![true, false] : Fin 2 → Bool) i = ![true, false] j → i = j) i j (congrArg Prod.fst e)
  have pre {l} {a} (h : ∀ x, lz (unif Bool) ((l ((![true, false], ()), fun _ => x) fun _ => some ()).via (Math.fill fun _ => ())) (fun _ => none) = a) :
      (world .closed _ (unif Bool)).Pr (((nameless X).late (d.map fun x _ => x) l).run (both X) ()) = a.toReal :=
    (pr_lz _).trans (congrArg _ (lz_draw.trans ((mean_map ..).trans (mean_all fun x =>
      (congrArg (fun p => lz _ (Prog.via _ p) _) (if_pos (inj x))).trans (h x)))))
  refine ⟨.classical ⟨le_rfl, fun _ => trivial⟩, (pre fun x => ?_).trans ENNReal.toReal_one, (pre fun x => ?_).trans half_real,
    (pre fun x => lz_end.trans (ind_pos fun h => absurd (@h 0 1 rfl) (by decide))).trans ENNReal.toReal_one,
    (pr_lz _).trans ((congrArg _ ((lz_new rfl).trans ((congrArg _ (funext fun u => lz_end.trans (ind_congr (by simp)))).trans (half true)))).trans half_real)⟩
  · exact (lz_new rfl).trans (mean_all fun y => (lz_old (v := y) (by simp)).trans (lz_end.trans (ind_pos ⟨nofun, rfl⟩)))
  · refine lz_draw.trans ((congrArg _ (funext fun y => lz_end.trans (ind_congr (p' := y 1 = y 0) ⟨fun ⟨s, a, b⟩ => ?_, fun e => ⟨.univ, by simp [e]⟩⟩))).trans ?_)
    · simp only [each, mean_bind', mean_pure']
      exact mean_all fun u => half u
    · by_cases 0 ∈ s <;> by_cases 1 ∈ s <;> simp_all
theorem marksClaim : MarksClaim := ⟨marks, proves, digested_holds, shared⟩
end Vrf.Qrom.Normal.Witness
