import Vrf.Symmetric.ManyIdeal.Proof.Gap
import Vrf.Symmetric.Ideal.Proof.Tie
/-! # Listing and telling for many owners -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many
open Classical Common Vrf.Core Qrom Function Vole Fintype
open scoped ENNReal
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {m : ℕ}

theorem marksL (c) : let S := (M.keyed.crowd m).values.guessing
    S.mark c = mark (M := pool M m) c ∧ Mode.onP (S := S) c = onP (M := pool M m) c ∧
      Mode.onH (S := S) c = onH (M := pool M m) c ∧ Mode.requests (S := S) c = req (M := pool M m) c ∧
      Mode.guesses (S := S) c = Mode.guesses (S := (pool M m).keyed.values.guessing) c := by
  rcases c with ((_ | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
abbrev Wins (w : List (Fin m × K)) (k : Sec M m) (l : Log (pool M m) (GA (pool M m)) fun _ : Empty => Unit) :=
  (∃ i, (i, M.offset (k i)) ∈ w) ∨ (pool M m).keyed.Early l
/-- The listing game, from its gap to the game with no keys. -/
theorem listing_le {ν E η c} (ok : M.Ok ν) (hE : Whole E) (hη : M.Guess η) {B : (M.keyed.crowd m).values.guessing.Player (List _)} {g g' : ℕ}
    (hg : ∀ pk, Law.Calls Mode.guesses (B pk) g) (hl : ∀ pk, Leaves (·.length ≤ g') (B pk))
    (a : |(M.world ν E).Pr (real gans (fun _ _ => ()) B Wins) - (beside (.random ν) E).Pr
      (keyless gans (fun _ _ => ()) B fun _ k r => Wins r.1.1 k r.1.2.2)| ≤ c) : M.keyed.listingAny m (M.world ν E) B ≤ c + g / card M.X + g' * η := by
  let S := (M.keyed.crowd m).values.guessing
  let W := Wins (M := M) (m := m)
  rw [funext fun c => (marksL c).2.2.2.2] at hg
  have r : M.keyed.listingAny m (M.world ν E) B = (M.world ν E).Pr (real gans (fun _ _ => ()) B W) := by
    have : S.host = honest (M := M) (m := m) (gans (M := pool M m)) fun _ _ => () := funext₂ fun c s => by
      rcases c with _ | _ | (a | _) | a <;> first | rfl | exact a.elim
    simp only [Keyed.listingAny, System.chance, System.game, Quantum.Code.run, bind_map_left, real]
    erw [this]
    refine congrArg _ (bind_congr fun a => bind_congr fun r => ?_)
    simp only [Keyed.listsAny, W, Wins, AsconVrf.early_iff]; rfl
  have η0 (x : Fin m × K) : mean (unif (Sec M m)) (fun k => ind (M.offset (k x.1) = x.2)) ≤ .ofReal η := by
    rw [mean_coord x.1 fun k => ind (M.offset k = x.2), mean_ind]
    exact (ENNReal.ofReal_toReal (by rw [← mean_ind]; exact mean_ind_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (hη x.2))
  have η1 : 0 ≤ η := le_trans ENNReal.toReal_nonneg (hη (M.offset 0))
  have i : (beside (.random ν) E).Pr (keyless gans (fun _ _ => ()) B fun _ k r => W r.1.1 k r.1.2.2) ≤
      g / card M.X + g' * η := one_le (tabled hE) (by positivity) fun t => by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos),
      ENNReal.ofReal_mul (by positivity), fixed_keyless _ _ ok]
    simp only [ENNReal.ofReal_natCast]
    refine mean_le _ fun pk _ => ?_
    rw [mean_comm]
    refine mean_le _ fun P _ => (mean_mono _ fun k _ => mean_ind_or_le _ _ _).trans ?_
    rw [mean_add, mean_const, add_comm, mean_comm]
    refine add_le_add (early_le (M := pool M m) t (pts pk) P (hg pk)) (mean_le _ fun r hr => (mean_mono _ fun k _ =>
      (ind_mono fun ⟨i, h⟩ => ⟨_, h, rfl⟩).trans (Modes.ind_list r.1 fun x => M.offset (k x.1) = x.2)).trans ?_)
    rw [Modes.mean_list _ _ fun (x : Fin m × K) (k : Sec M m) => ind (M.offset (k x.1) = x.2)]
    exact (Modes.list_le _ fun x _ => η0 x).trans (by gcongr; exact_mod_cast serve_leaves (hl pk) _ _ _ r hr)
  rw [r]; linarith [(abs_le.1 a).2]
theorem listing (hT : Select.Tuples) : ListingAny := by
  intro Z G K V RG _ M ν E m μ r t f ε η ok ap hE hε hη B q d h q' d' u n g g' ⟨b1, b2, b3⟩ hg hl
  rw [funext fun c => (marksL c).1] at b1 b2
  rw [funext fun c => (marksL c).2.1] at b1; rw [funext fun c => (marksL c).2.2.1] at b2; rw [funext fun c => (marksL c).2.2.2.1] at b3
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε.2.1
  refine (listing_le ok hE hη hg hl (gap gans (fun _ _ => ()) Keyed.inGames.1 hT ok ap hE (η := 0) hε (·.elim) b1 b2 b3 (by positivity) _)).trans ?_
  rw [splitAny]; push_cast; linarith

def tsee (ok : Option (Sec M m)) (g : Fin m × K) : Option M.Key :=
  ok.bind fun k => if g.2 = M.offset (k g.1) then some (k g.1) else none
theorem blank_eq (g pk P ν) (p : Prog _ (Rep (pool M m) (fun _ : Empty => Unit) fun _ : Fin m × K => Option M.Key) Prop) (l T s)
    (hs : ∀ x, T (.inr x) = (s.1.find? fun e => @decide (e.1 = x) (propDecidable _)).map (·.2.2)) :
    mean (fixed (join g (both P)) ((p.serve ((M.keyed.blankAny m ν).game fun _ => unif M.X).host ((), l)).serve
      (keeps ((M.keyed.blankAny m ν).game fun _ => unif M.X).ν) T)) (fun r => ind r.1.1) =
      mean (fixed g (p.serve (below tans tsee pk P none) s)) fun r => ind r.1 := by
  induction p generalizing l T s with
  | ret a => exact (mean_pure _ _).trans (mean_pure (a, s) fun r => ind r.1).symm
  | draw d f ih => exact (mean_bind _ _ _).trans ((congrArg _ (funext fun b => ih b l T s hs)).trans (mean_bind _ _ _).symm)
  | ask x f ih =>
    rcases x with (z | x) | x | a | x
    iterate 2 exact ih _ l T s hs
    · show mean (fixed _ ((keeps ((M.keyed.blankAny m ν).game fun _ => unif M.X).ν (.inr (.inr x)) T).bind fun r : M.X × _ =>
        ((f (some r.1)).serve _ ((), l)).serve _ r.2)) _ = _
      have := hs x
      simp only [Prog.serve, below, owner, keeps]
      split <;> rename_i h1 <;> split <;> rename_i h2 <;> rw [h1, h2] at this <;> cases this
      · exact ih _ l T (s.1, _) hs
      · refine (mean_bind _ _ _).trans (.trans (congrArg _ (funext fun y : M.X => ih _ l _ (s.1 ++ [(x, M.block _ (g (.inl (pts pk x))), y)],
          ⟨.output x, some y⟩ :: s.2) fun x' => ?_)) ?_)
        · by_cases e : x' = x
          · subst e; simp [List.find?_append, h2]; exact update_self ..
          · simp [List.find?_append, Ne.symm e]; exact (Proof.up_ne fun u => e (Sum.inr.inj u)).trans (hs x')
        · exact (mean_coin M g _).symm.trans (mean_fixed g (coin M) _ _).symm
    · exact a.elim
    · exact ih _ l T s hs
theorem marksT (c) : let S := M.keyed.testedAny m
    S.mark c = mark (M := pool M m) c ∧ Mode.onP (S := S) c = onP (M := pool M m) c ∧
      Mode.onH (S := S) c = onH (M := pool M m) c ∧ Mode.requests (S := S) c = req (M := pool M m) c := by
  rcases c with ((_ | _) | _) | _ | _ | _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem tsee_le {η} (hη : M.Guess η) (x : Fin m × K) : mass (unif (Sec M m)) {s | tsee (some s) x ≠ tsee none x} ≤ η := by
  refine le_trans (le_of_eq ?_) (hη x.2)
  rw [Select.mass_eq, Select.mass_eq, ← mean_coord (α := M.Key) x.1]
  simp [tsee, eq_comm]
theorem telling_eq {ν E} (ok : M.Ok ν) (hE : Whole E) (B : (M.keyed.testedAny m).Player Prop) : M.keyed.tellingAny m (M.world ν E) (unif _) (unif _) B =
    |(M.world ν E).Pr (real tans tsee B fun a _ _ => a) - (beside (.random ν) E).Pr (keyless tans tsee B fun _ _ r => r.1.1)| := by
  let S := M.keyed.testedAny m
  have r : S.real (M.world ν E) B = (M.world ν E).Pr (real tans tsee B fun a _ _ => a) := by
    have : S.host = honest tans tsee := funext₂ fun c s => by
      rcases c with _ | _ | a | _ <;> first | rfl | exact a.elim
    simp only [Proof.realIsChance _ _ _ _ _, System.chance, System.game, Quantum.Code.run, this]
    simp only [S, bind_map_left, real]; rfl
  have i : (M.world ν E).Pr (((M.keyed.blankAny m (unif _)).game fun _ => unif M.X).run B ()) =
      (beside (.random ν) E).Pr (keyless tans tsee B fun _ _ r => r.1.1) := by
    rw [Env.Pr, Mode.world, idealPerm, law_table]
    refine Proof.pr_eq (tabled hE) fun g => ?_
    rw [fixed_keyless _ _ ok]
    simp only [← mean_ind_true, mean_fixed, mean_fixed_map, fixed_drop, Layer.run, aside,
      show ∀ (β : Type) (p : PMF β), fixed g (sample p) = p from fun _ _ => PMF.bind_pure _, mean_const]
    rw [mean_comm, unif_pi]
    refine congrArg _ (funext fun P => (mean_bind _ _ _).trans (congrArg _ (funext fun pk => ?_)))
    rw [← blank_eq g pk P (unif _) (B pk) [] (fun _ => none) ([], []) fun _ => rfl]
    show mean (fixed _ (Prog.serve _ ((B pk).serve _ ((), []) >>= _) _)) _ = _
    erw [serve_seq, mean_fixed]
    exact congrArg _ (funext fun r => mean_pure _ _)
  rw [Keyed.tellingAny, System.Sim.delta, r, i]
theorem telling (hT : Select.Tuples) : TellingAny := by
  intro Z G K V RG _ M ν E m μ r t f ε η ok ap hE hε hη B q d h q' d' u n ⟨b1, b2, b3⟩
  rw [funext fun c => (marksT c).1] at b1 b2
  rw [funext fun c => (marksT c).2.1] at b1; rw [funext fun c => (marksT c).2.2.1] at b2; rw [funext fun c => (marksT c).2.2.2] at b3
  have t := tsee_le (m := m) hη
  rw [telling_eq ok hE, ← min_add_add_right]
  have W : 0 ≤ work q (max d (n + 1 : ℕ)) h := sq_nonneg _
  have ε0 : 0 ≤ ε := le_trans (by positivity) hε.2.1
  have : 0 ≤ max (2 * ε) η := le_max_of_le_left (by linarith)
  refine le_min ((gap tans tsee Keyed.inGames.1 hT ok ap hE hε t b1 b2 b3 (by positivity) _).trans ?_)
    ((gap tans tsee Keyed.inGames.2 hT ok ap hE hε t b1 b2 b3 (by positivity) _).trans ?_) <;>
    simp only [splitAny, roundsAny] <;> push_cast <;> linarith
end Vrf.Symmetric.Ideal.Many
