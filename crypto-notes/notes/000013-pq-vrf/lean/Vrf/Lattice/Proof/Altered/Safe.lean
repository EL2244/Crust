import Vrf.Lattice.Proof.Altered.Plan
import Vrf.Lattice.Proof.Altered.Tools
import Vrf.Lattice.Proof.Bytes.Main
/-! # The points that the simulator sets answer no new proof, but for a chance at each request -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Vrf.Core Vrf.Lattice.Streams Vrf.Math
open scoped ENNReal
variable {P : Params} {G : Type} {RG : G → Type}

/-- The first message of a body. -/
def message (K : Head P) (K7 : Binding P) (v : Vec P.n6) (b claim : Bytes) : Bytes :=
  let r := (decode P.tables K b).1; firstMessage K7 v claim r.1 (fan K (low r.1) r.2.2)
theorem message_inj {K7 : Binding P} {v v' claim claim' c c' z z'} (e : firstMessage K7 v claim c z = firstMessage K7 v' claim' c' z') :
    claim = claim' ∧ bindCells K7 c z = bindCells K7 c' z' := by
  have l := congrArg List.length e
  simp only [firstMessage, List.length_append, toLE_length, bindCells_length, valueCells_length] at l
  simp only [firstMessage, List.append_assoc] at e
  obtain ⟨-, e⟩ := List.append_inj e (by simp)
  obtain ⟨rfl, e⟩ := List.append_inj e (by omega)
  exact ⟨rfl, (List.append_inj e (bindCells_length.trans bindCells_length.symm)).1⟩
/-- Each point that is set asks for a challenge, and the proofs that lead to it were given. -/
def Safe (k : Public P) (given : List (Input × Option Bytes)) (set : List (Bytes × P.Stream)) : Prop := ∀ e ∈ set,
  (∃ x d, e.1 = hashIn P k.pk x 1 d) ∧ ∀ x v b claim, b.length = P.body → (decode P.tables k.K b).2 = 0 →
    e.1 = hashIn P k.pk x 1 (message k.K k.K7 v b claim) → (x, some (b ++ claim)) ∈ given
theorem Safe.more {k : Public P} {given set} (h : Safe k given set) (a) : Safe k (a :: given) set :=
  fun e he => ⟨(h e he).1, fun x v b claim l z m => .tail _ ((h e he).2 x v b claim l z m)⟩
/-- The chance that an end clashes. -/
def clashes (K : Head P) (K7 : Binding P) : ℝ≥0∞ := mean (ends P) fun o => ind (∃ y, o = some y ∧ Bounded y ∧ Clash K K7 y)
/-- A shown end whose cells another body has. -/
def Copied (K : Head P) (K7 : Binding P) (v : Verdict P) : Prop := ∃ y body, v = .passed y body ∧ ∃ b : Bytes, b.length = P.body ∧
  (decode P.tables K b).2 = 0 ∧ cells K K7 b = bindCells K7 y.1 (y.expand K) ∧ body ≠ some b
theorem mean_copied (K : Head P) (K7 : Binding P) (v claim) :
    mean ((ends P).map (judge K K7 v claim)) (fun u => ind (Copied K K7 u)) ≤ clashes K K7 := by
  rw [mean_map]
  refine mean_ind_mono _ fun o _ ⟨y, body, e, h⟩ => ?_
  cases o with
  | none => cases e
  | some y' =>
    simp only [judge] at e
    split_ifs at e with h1 h2
    all_goals cases e
    exact ⟨_, rfl, h1, h⟩
theorem worst_untilBody {f : Prog G RG (Verdict P)} {E : Verdict P → Prop} {c : ℝ≥0∞} (h : worst f (fun v => ind (E v)) ≤ c)
    (l : List ℕ) : worst (untilBody (fun _ => f) l) (fun r => ind (∃ v ∈ r.2, E v)) ≤ l.length * c := by
  induction l with
  | nil => exact (ind_neg (by simp)).trans_le zero_le
  | cons a l ih =>
    rw [untilBody, worst_bind, List.length_cons, Nat.cast_add_one, add_mul, one_mul, add_comm]
    refine (worst_mono (g' := fun v => ind (E v) + l.length * c) fun v _ => ?_).trans
      ((worst_add ..).trans (add_le_add h (worst_le fun _ _ => le_rfl)))
    split_ifs
    · exact (ind_mono (by simp)).trans le_self_add
    · rw [worst_map]
      refine (worst_mono fun r _ => (ind_mono (by simp)).trans (ind_or_le (E v) (∃ v ∈ r.2, E v))).trans ((worst_add ..).trans ?_)
      exact add_le_add (worst_le fun _ _ => le_rfl) ih
theorem can_untilBody {f : ℕ → Prog G RG (Verdict P)} {l : List ℕ} {r} (c : Can (untilBody f l) r) :
    ∀ v ∈ r.2, ∀ b, v.body = some b → r.1 = some b := by
  induction l generalizing r with
  | nil => obtain rfl : (none, []) = r := c; simp
  | cons a l ih =>
    obtain ⟨v, -, c⟩ := can_bind.1 c
    split_ifs at c with h
    · obtain rfl : (v.body, [v]) = r := c; simp
    · obtain ⟨u, c', rfl⟩ := can_map.1 c
      intro w hw b e
      rcases List.mem_cons.1 hw with rfl | hw
      exacts [(h (by simp [e])).elim, ih c' w hw b e]
theorem can_foldlM {α β γ : Type} {f : List β → α → Prog G RG (List β)} {pt : β → γ} {E : α → γ → Prop}
    (hf : ∀ l a l', Can (f l a) l' → ∀ e ∈ l', e ∈ l ∨ E a (pt e)) {vs : List α} {l l'} (c : Can (vs.foldlM f l) l') :
    ∀ e ∈ l', e ∈ l ∨ ∃ a ∈ vs, E a (pt e) := by
  induction vs generalizing l with
  | nil => obtain rfl : l = l' := c; exact fun e he => .inl he
  | cons a vs ih =>
    obtain ⟨m, c, c'⟩ := can_bind.1 c
    intro e he
    rcases ih c' e he with h | ⟨b, hb, h⟩
    exacts [(hf _ _ _ c e h).imp_right fun h => ⟨a, .head _, h⟩, .inr ⟨b, .tail _ hb, h⟩]

/-- **One request for a proof.** -/
theorem worst_simProve (H : Bytes → Prog G RG P.Stream) (claim : Input → Prog G RG (Option Bytes)) (k : Public P) (x rnd)
    {s : Notes P} {given} (h : Safe k given s.1) :
    worst (simProve H claim k x rnd s) (fun r => ind (¬ Safe k ((x, r.1.1) :: given) r.2.1)) ≤ 4096 * clashes k.K k.K7 := by
  have old (a) : ind (¬ Safe k (a :: given) s.1) ≤ 4096 * clashes k.K k.K7 := (ind_neg (not_not.2 (h.more a))).trans_le zero_le
  unfold simProve
  split
  · exact old _
  rw [worst_bind]; refine worst_le fun σ _ => ?_
  rw [worst_bind]; refine worst_le fun c _ => ?_
  rcases c with _ | c
  · exact old _
  dsimp only
  have n := List.length_range (n := 4096)
  generalize List.range 4096 = tries at n ⊢
  rw [worst_bind]
  refine (worst_mono fun r hr => ?_).trans ((worst_untilBody (E := Copied k.K k.K7) (mean_copied k.K k.K7 (inputVec P σ) c)
    tries).trans_eq (by simp [n]))
  rw [worst_bind]; refine worst_le fun l hl => ind_mono fun bad => by_contra fun no => bad fun e he => ?_
  have key := can_foldlM (pt := Prod.fst) (E := fun v p => ∃ y body, v = .passed y body ∧
      p = hashIn P k.pk x 1 (y.message k.K k.K7 (inputVec P σ) c)) (fun l v l' c e he => by
    cases v with
    | passed y body =>
      obtain ⟨u, -, rfl⟩ := can_map.1 c
      exact (List.mem_cons.1 he).symm.imp_right fun e => ⟨y, body, rfl, congrArg Prod.fst e⟩
    | _ => obtain rfl : l = l' := c; exact .inl he) hl e he
  rcases key with he | ⟨v, hv, y, body, rfl, pt⟩
  · exact h.more _ e he
  · refine ⟨⟨_, _, pt⟩, fun x' v b claim' len zero m => ?_⟩
    obtain ⟨-, rfl, -, m1⟩ := (hashIn_inj rfl).1 (pt.symm.trans m)
    obtain ⟨rfl, m2⟩ := message_inj m1
    have e : body = some b := by_contra fun ne => no ⟨_, hv, y, body, rfl, b, len, zero, m2.symm, ne⟩
    have := can_untilBody hr _ hv b e
    exact List.mem_cons.2 (.inl (by simp only [this, Option.map_some]))
end Vrf.Lattice.Altered
